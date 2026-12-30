import AprenderLeanCore.AprCode.AirGapPolicy

set_option autoImplicit false

/-!
# Public Speech Release Gate (`WAPR-HF-SHOWCASE-001`, whisper.apr#250)

Kernel-checked release policy composing with `AprenderLean.Core.AprCode.PV001`
(`AirGapPolicy`) to enforce the 4-gate public Hugging Face release bar:
- `private_speaker_always_blocked`: private speaker data (`public-release privacy policy` wall) is
  unconditionally blocked from public release.
- `gpl_always_blocked`: copyleft GPL artifacts are unconditionally blocked.
- `oversized_int4_blocked`: INT4 artifacts exceeding `maxInt4Bytes` are blocked.
- `missing_cert_blocked`: bundles lacking a Lean certificate are blocked.
- `airgap_telemetry_blocked`: any enabled telemetry is unconditionally blocked.
- `clean_public_release_allowed`: a clean public permissive manifest within
  budget with attribution, BLAKE3 receipt, Lean certificate, and compliant
  air-gap egress is permitted.
-/

namespace AprenderLean.Core.Speech

/-- Provenance classification enforcing the `public-release privacy policy` public/private data wall. -/
inductive DataOrigin where
  | publicPermissive
  | privateSpeaker
  deriving DecidableEq, Repr

/-- License classification for public speech artifacts. -/
inductive LicenseKind where
  | mit
  | apache2
  | ccBy4
  | gpl
  deriving DecidableEq, Repr

/-- Release manifest evaluated by the public speech publication gate. -/
structure ReleaseManifest where
  origin : DataOrigin
  license : LicenseKind
  int4Bytes : Nat
  maxInt4Bytes : Nat
  hasAttribution : Bool
  hasBlake3Receipt : Bool
  hasLeanCert : Bool
  egress : AprCode.PV001.EgressAttempt
  deriving DecidableEq, Repr

/-- Predicate checking whether data origin is cleared for public release. -/
def isPublicOrigin : DataOrigin → Bool
  | .publicPermissive => true
  | .privateSpeaker => false

/-- Predicate checking whether license is permissive (`MIT`, `Apache-2.0`, `CC-BY-4.0`). -/
def isPermissiveLicense : LicenseKind → Bool
  | .mit => true
  | .apache2 => true
  | .ccBy4 => true
  | .gpl => false

/-- Decide whether a speech artifact manifest satisfies all public release gates. -/
def allowPublicRelease (m : ReleaseManifest) : Bool :=
  isPublicOrigin m.origin &&
  isPermissiveLicense m.license &&
  decide (m.int4Bytes ≤ m.maxInt4Bytes) &&
  m.hasAttribution &&
  m.hasBlake3Receipt &&
  m.hasLeanCert &&
  AprCode.PV001.allowEgress m.egress

/-- Private speaker data is unconditionally blocked from public release (`public-release privacy policy`). -/
theorem private_speaker_always_blocked (m : ReleaseManifest)
    (h : m.origin = .privateSpeaker) :
    allowPublicRelease m = false := by
  unfold allowPublicRelease
  rw [h]
  rfl

/-- GPL-licensed artifacts are unconditionally blocked from public release. -/
theorem gpl_always_blocked (m : ReleaseManifest)
    (h : m.license = .gpl) :
    allowPublicRelease m = false := by
  unfold allowPublicRelease
  rw [h]
  cases m.origin <;> rfl

/-- INT4 bundles exceeding the byte budget are unconditionally blocked. -/
theorem oversized_int4_blocked (m : ReleaseManifest)
    (h : m.int4Bytes > m.maxInt4Bytes) :
    allowPublicRelease m = false := by
  unfold allowPublicRelease
  have hnot : ¬(m.int4Bytes ≤ m.maxInt4Bytes) := by omega
  have hdec : decide (m.int4Bytes ≤ m.maxInt4Bytes) = false := decide_eq_false hnot
  rw [hdec]
  simp

/-- Bundles without a Lean certificate are unconditionally blocked. -/
theorem missing_cert_blocked (m : ReleaseManifest)
    (h : m.hasLeanCert = false) :
    allowPublicRelease m = false := by
  unfold allowPublicRelease
  rw [h]
  simp

/-- Any enabled telemetry is unconditionally blocked via `AirGapPolicy`. -/
theorem airgap_telemetry_blocked (m : ReleaseManifest)
    (h : m.egress.telemetryEnabled = true) :
    allowPublicRelease m = false := by
  unfold allowPublicRelease
  have heg : AprCode.PV001.allowEgress m.egress = false := by
    unfold AprCode.PV001.allowEgress
    rw [h]
    rfl
  rw [heg]
  simp

/-- A clean public permissive manifest satisfying all gates is permitted. -/
theorem clean_public_release_allowed (m : ReleaseManifest)
    (horigin : m.origin = .publicPermissive)
    (hlic : m.license = .mit ∨ m.license = .apache2 ∨ m.license = .ccBy4)
    (hsize : m.int4Bytes ≤ m.maxInt4Bytes)
    (hattr : m.hasAttribution = true)
    (hblake : m.hasBlake3Receipt = true)
    (hcert : m.hasLeanCert = true)
    (hegress : AprCode.PV001.allowEgress m.egress = true) :
    allowPublicRelease m = true := by
  unfold allowPublicRelease
  have hdec : decide (m.int4Bytes ≤ m.maxInt4Bytes) = true := decide_eq_true hsize
  cases hlic with
  | inl h =>
    simp [horigin, h, isPublicOrigin, isPermissiveLicense, hdec, hattr, hblake, hcert, hegress]
  | inr h =>
    cases h with
    | inl h =>
      simp [horigin, h, isPublicOrigin, isPermissiveLicense, hdec, hattr, hblake, hcert, hegress]
    | inr h =>
      simp [horigin, h, isPublicOrigin, isPermissiveLicense, hdec, hattr, hblake, hcert, hegress]

end AprenderLean.Core.Speech
