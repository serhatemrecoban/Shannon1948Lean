/-
Public API exporter adapted from PerfectFunctionalRepresentationsLean (Apache-2.0).
-/
import Lean
import ShannonCaseStudy
import SC01PrefixConsumer
import SC01ChannelConsumer
import SC02Equivocation
import SC02EquivocationExample
import SC03PrefixEstimate
import SC03PrefixExamples
import SC04CoverCount
import SC04TypicalSequences
import SC04CoverExamples
import SC05Figure12aChannel
import SC05Figure12aCapacity
import SC05Figure12aChecks
import SC06SourceTransmission
import SC06TransmissionExamples
import SC07FairBitFidelity
import SC07ExactDistortion
import SC07FidelityChecks
import SC08PrefixError
import SC08EndpointRates
import SC08CapacityBoundary

set_option maxHeartbeats 0
set_option pp.maxSteps 1000000
set_option pp.deepTerms true
set_option pp.proofs true

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for target in env.header.moduleNames do
    let owner := target.toString
    if owner == "ShannonCaseStudy" || owner.startsWith "SC0" then
      let some idx := env.header.moduleNames.findIdx? (· == target)
        | throwError "Module not found: {target}"
      let data := env.header.moduleData[idx]!
      liftIO <| IO.println s!"SHANNON_API_MODULE {(toJson owner).compress}"
      for i in *...data.constNames.size do
        let name := data.constNames[i]!
        let info := data.constants[i]!
        if isPrivateName name || name.isInternalDetail || name.hasMacroScopes then
          continue
        if ← liftTermElabM (isAutoDeclOrPrivate_Internal name) then
          continue
        if let .recInfo _ := info then
          continue
        let some ranges ← findDeclarationRanges? name
          | do
            liftIO <| IO.println s!"SHANNON_API_NO_RANGE {(toJson name.toString).compress}"
            continue
        let signature ← liftTermElabM do
          return (← Meta.ppExpr info.type).pretty 110
        let doc ← liftIO <| findDocString? env name
        let kind := if env.isProjectionFn name then "projection" else match info with
          | .defnInfo d => if d.hints.isAbbrev then "abbrev" else "def"
          | .thmInfo _ => "theorem"
          | .inductInfo _ => if isStructure env name then "structure" else "inductive"
          | .ctorInfo _ => "constructor"
          | .recInfo _ => "recursor"
          | .axiomInfo _ => "axiom"
          | .opaqueInfo _ => "opaque"
          | .quotInfo _ => "quotient"
        let row := Json.mkObj [
          ("module", toJson owner), ("name", toJson name.toString),
          ("kind", toJson kind), ("type", toJson signature),
          ("universes", toJson (info.levelParams.map Name.toString)),
          ("documentation", toJson (doc.getD "")),
          ("line", toJson ranges.selectionRange.pos.line),
          ("end_line", toJson ranges.range.endPos.line)]
        liftIO <| IO.println s!"SHANNON_API_DECL {row.compress}"
