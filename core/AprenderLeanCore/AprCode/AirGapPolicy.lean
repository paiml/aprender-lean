/-!
# AprenderLean.Core.AprCode.PV001

PV-CODE-001: Zero-telemetry and air-gap egress policy contract for `apr code`.
Verifies that local air-gap mode never permits external network sockets and that
telemetry collection is unconditionally blocked across all modes and endpoints.
Zero external dependencies (pure Lean 4).
-/

namespace AprenderLean.Core.AprCode.PV001

/-- Execution network mode for an `apr code` session. -/
inductive RunMode where
  | localAirGap
  | explicitRemote
  deriving DecidableEq, Repr

/-- Target endpoint category for an outbound connection attempt. -/
inductive EndpointKind where
  | loopbackOnly
  | unixSocket
  | externalNetwork
  deriving DecidableEq, Repr

/-- An outbound egress attempt evaluated against the air-gap and telemetry policy. -/
structure EgressAttempt where
  mode : RunMode
  endpoint : EndpointKind
  telemetryEnabled : Bool
  deriving DecidableEq, Repr

/-- Decide whether an outbound egress attempt is permitted by policy. -/
def allowEgress (a : EgressAttempt) : Bool :=
  if a.telemetryEnabled then
    false
  else
    match a.mode, a.endpoint with
    | RunMode.localAirGap, EndpointKind.loopbackOnly => true
    | RunMode.localAirGap, EndpointKind.unixSocket => true
    | RunMode.localAirGap, EndpointKind.externalNetwork => false
    | RunMode.explicitRemote, _ => true

/-- Local air-gap mode never permits outbound external network sockets. -/
theorem airgap_blocks_external (tel : Bool) :
    allowEgress { mode := RunMode.localAirGap, endpoint := EndpointKind.externalNetwork, telemetryEnabled := tel } = false := by
  unfold allowEgress
  cases tel <;> rfl

/-- Telemetry collection is unconditionally forbidden across all modes and endpoints. -/
theorem telemetry_always_blocked (m : RunMode) (e : EndpointKind) :
    allowEgress { mode := m, endpoint := e, telemetryEnabled := true } = false := by
  rfl

end AprenderLean.Core.AprCode.PV001
