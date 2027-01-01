module

public import SymPlGH.Problem.CSPEncoding
public import Mathlib.Tactic

/-!
# The fixed finite face-gauge language of a charged group palette

A face function has a tuple of host coordinates followed by its charge.
The left and right probe gates test its support and multiply a probe by
that charge. The language also contains equality, the identity pin, and
the unary constant-one function. Reversing the two probe ports gives the
inverse-letter gate without adding a language label.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

open scoped Classical

/-- A bent-generator face function, with its final coordinate carrying
the group charge. The earlier coordinates are the face and prefix
variables of the gauge presentation. -/
structure GroupFaceFunction (G R : Type) where
  hostArity : ℕ
  weight : (Fin (hostArity + 1) → G) → R

variable {G R : Type} {d n : ℕ} [Group G]

/-- The ordered host-and-charge tuple extracted from a gate scope. -/
def GroupFaceFunction.gateTuple
    (f : GroupFaceFunction G R)
    (states : Fin d ≃ G)
    (assignment : Fin (f.hostArity + 3) → Fin d) :
    Fin (f.hostArity + 1) → G :=
  fun port => states (assignment ⟨port.val, by omega⟩)

/-- The charge in the final host coordinate of a gate scope. -/
def GroupFaceFunction.gateCharge
    (f : GroupFaceFunction G R)
    (states : Fin d ≃ G)
    (assignment : Fin (f.hostArity + 3) → Fin d) : G :=
  states (assignment ⟨f.hostArity, by omega⟩)

/-- The first probe port of a gate scope. -/
def GroupFaceFunction.gateProbeIn
    (f : GroupFaceFunction G R)
    (states : Fin d ≃ G)
    (assignment : Fin (f.hostArity + 3) → Fin d) : G :=
  states (assignment ⟨f.hostArity + 1, by omega⟩)

/-- The second probe port of a gate scope. -/
def GroupFaceFunction.gateProbeOut
    (f : GroupFaceFunction G R)
    (states : Fin d ≃ G)
    (assignment : Fin (f.hostArity + 3) → Fin d) : G :=
  states (assignment ⟨f.hostArity + 2, by omega⟩)

/-- Put a host-and-charge tuple followed by two probe states into the
gate's ordered port list. -/
def GroupFaceFunction.gateLocalAssignment
    (f : GroupFaceFunction G R)
    (host : Fin (f.hostArity + 1) → Fin d)
    (probeIn probeOut : Fin d) :
    Fin (f.hostArity + 3) → Fin d :=
  fun port =>
    if h : port.val < f.hostArity + 1 then
      host ⟨port.val, h⟩
    else if port.val = f.hostArity + 1 then
      probeIn
    else probeOut

omit [Group G] in
/-- The local gate assignment built from `host`, `probeIn` and `probeOut` takes the value `host
    port` at each host port `port`. -/
@[simp] theorem GroupFaceFunction.gateLocalAssignment_host
    (f : GroupFaceFunction G R)
    (host : Fin (f.hostArity + 1) → Fin d)
    (probeIn probeOut : Fin d)
    (port : Fin (f.hostArity + 1)) :
    f.gateLocalAssignment host probeIn probeOut
        ⟨port.val, by omega⟩ = host port := by
  have h : port.val < f.hostArity + 1 := port.isLt
  simp [gateLocalAssignment, h]

omit [Group G] in
/-- The local gate assignment takes the input probe value at the position after the host ports. -/
@[simp] theorem GroupFaceFunction.gateLocalAssignment_probeIn
    (f : GroupFaceFunction G R)
    (host : Fin (f.hostArity + 1) → Fin d)
    (probeIn probeOut : Fin d) :
    f.gateLocalAssignment host probeIn probeOut
        ⟨f.hostArity + 1, by omega⟩ = probeIn := by
  simp [gateLocalAssignment]

omit [Group G] in
/-- The local gate assignment takes the output probe value at position `hostArity + 2`. -/
@[simp] theorem GroupFaceFunction.gateLocalAssignment_probeOut
    (f : GroupFaceFunction G R)
    (host : Fin (f.hostArity + 1) → Fin d)
    (probeIn probeOut : Fin d) :
    f.gateLocalAssignment host probeIn probeOut
        ⟨f.hostArity + 2, by omega⟩ = probeOut := by
  simp [gateLocalAssignment]

omit [Group G] in
/-- The gate tuple of the local gate assignment is the tuple of states of the host ports, `fun port
    => states (host port)`. -/
@[simp] theorem GroupFaceFunction.gateTuple_local
    (f : GroupFaceFunction G R)
    (states : Fin d ≃ G)
    (host : Fin (f.hostArity + 1) → Fin d)
    (probeIn probeOut : Fin d) :
    f.gateTuple states
        (f.gateLocalAssignment host probeIn probeOut) =
      fun port => states (host port) := by
  funext port
  simp [gateTuple]

omit [Group G] in
/-- The gate charge of the local gate assignment built from `host`, `probeIn` and `probeOut` is the
    state of the last host port, `states (host ⟨f.hostArity, _⟩)`. -/
@[simp] theorem GroupFaceFunction.gateCharge_local
    (f : GroupFaceFunction G R)
    (states : Fin d ≃ G)
    (host : Fin (f.hostArity + 1) → Fin d)
    (probeIn probeOut : Fin d) :
    f.gateCharge states
        (f.gateLocalAssignment host probeIn probeOut) =
      states (host ⟨f.hostArity, by omega⟩) := by
  simpa only [gateCharge] using congrArg states
    (f.gateLocalAssignment_host host probeIn probeOut
      ⟨f.hostArity, by omega⟩)

omit [Group G] in
/-- The input probe read from the local gate assignment is the state of the input probe. -/
@[simp] theorem GroupFaceFunction.gateProbeIn_local
    (f : GroupFaceFunction G R)
    (states : Fin d ≃ G)
    (host : Fin (f.hostArity + 1) → Fin d)
    (probeIn probeOut : Fin d) :
    f.gateProbeIn states
        (f.gateLocalAssignment host probeIn probeOut) =
      states probeIn := by
  simp [gateProbeIn]

omit [Group G] in
/-- The output probe of the local gate assignment is the group state of the output probe value. -/
@[simp] theorem GroupFaceFunction.gateProbeOut_local
    (f : GroupFaceFunction G R)
    (states : Fin d ≃ G)
    (host : Fin (f.hostArity + 1) → Fin d)
    (probeIn probeOut : Fin d) :
    f.gateProbeOut states
        (f.gateLocalAssignment host probeIn probeOut) =
      states probeOut := by
  simp [gateProbeOut]

/-- The face-function entry itself. -/
def GroupFaceFunction.faceSignature
    (f : GroupFaceFunction G R)
    (states : Fin d ≃ G) :
    Signature R d (f.hostArity + 1) :=
  fun assignment => f.weight (fun port => states (assignment port))

/-- A left charge gate is supported exactly on the face function's
nonzero host tuples and obeys `s' = q s`. -/
noncomputable def GroupFaceFunction.leftGateSignature
    [Zero R] [One R]
    (f : GroupFaceFunction G R)
    (states : Fin d ≃ G) :
    Signature R d (f.hostArity + 3) :=
  fun assignment =>
    if f.weight (f.gateTuple states assignment) ≠ 0 ∧
        f.gateProbeOut states assignment =
          f.gateCharge states assignment *
            f.gateProbeIn states assignment
    then 1 else 0

/-- A right charge gate obeys `s' = s q` on the same support. -/
noncomputable def GroupFaceFunction.rightGateSignature
    [Zero R] [One R]
    (f : GroupFaceFunction G R)
    (states : Fin d ≃ G) :
    Signature R d (f.hostArity + 3) :=
  fun assignment =>
    if f.weight (f.gateTuple states assignment) ≠ 0 ∧
        f.gateProbeOut states assignment =
          f.gateProbeIn states assignment *
            f.gateCharge states assignment
    then 1 else 0

/-- On the local gate assignment, the left gate signature is `1` exactly when the host tuple has
    nonzero weight and `probeOut = c * probeIn` in `G`, where `c` is the state of the last host
    port; otherwise it is `0`. -/
@[simp] theorem GroupFaceFunction.leftGateSignature_local
    [Zero R] [One R]
    (f : GroupFaceFunction G R)
    (states : Fin d ≃ G)
    (host : Fin (f.hostArity + 1) → Fin d)
    (probeIn probeOut : Fin d) :
    f.leftGateSignature states
        (f.gateLocalAssignment host probeIn probeOut) =
      if f.weight (fun port => states (host port)) ≠ 0 ∧
          states probeOut =
            states (host ⟨f.hostArity, by omega⟩) *
              states probeIn
      then 1 else 0 := by
  simp [leftGateSignature]

/-- On the local gate assignment, the right gate signature is `1` exactly when the host tuple has
    nonzero weight and `probeOut = probeIn * c` in `G`, where `c` is the state of the last host
    port; otherwise it is `0`. -/
@[simp] theorem GroupFaceFunction.rightGateSignature_local
    [Zero R] [One R]
    (f : GroupFaceFunction G R)
    (states : Fin d ≃ G)
    (host : Fin (f.hostArity + 1) → Fin d)
    (probeIn probeOut : Fin d) :
    f.rightGateSignature states
        (f.gateLocalAssignment host probeIn probeOut) =
      if f.weight (fun port => states (host port)) ≠ 0 ∧
          states probeOut =
            states probeIn *
              states (host ⟨f.hostArity, by omega⟩)
      then 1 else 0 := by
  simp [rightGateSignature]

/-- Equality on two group states. -/
noncomputable def groupEqualitySignature [Zero R] [One R] : Signature R d 2 :=
  fun assignment => if assignment 0 = assignment 1 then 1 else 0

/-- Pin a group-valued variable to the identity. -/
noncomputable def groupIdentityPinSignature [Zero R] [One R]
    (states : Fin d ≃ G) : Signature R d 1 :=
  fun assignment => if states (assignment 0) = 1 then 1 else 0

/-- A unary constant-one signature, including on isolated variables. -/
def groupOneSignature [One R] : Signature R d 1 :=
  fun _ => 1

def faceGaugeArity
    (faces : Fin n → GroupFaceFunction G R) :
    Fin (n + (n + (n + 3))) → ℕ :=
  Fin.addCases
    (fun label => (faces label).hostArity + 1)
    (Fin.addCases
      (fun label => (faces label).hostArity + 3)
      (Fin.addCases
        (fun label => (faces label).hostArity + 3)
        (fun label => if label = (0 : Fin 3) then 2 else 1)))

noncomputable def faceGaugeSignature
    [Zero R] [One R]
    (states : Fin d ≃ G)
    (faces : Fin n → GroupFaceFunction G R) :
    (label : Fin (n + (n + (n + 3)))) →
      Signature R d (faceGaugeArity faces label) :=
  Fin.addCases
    (fun label => by
      simpa only [faceGaugeArity, Fin.addCases_left] using
        (faces label).faceSignature states)
    (Fin.addCases
      (fun label => by
        simpa only [faceGaugeArity, Fin.addCases_right,
          Fin.addCases_left] using
          (faces label).leftGateSignature states)
      (Fin.addCases
        (fun label => by
          simpa only [faceGaugeArity, Fin.addCases_right,
            Fin.addCases_left] using
            (faces label).rightGateSignature states)
        (fun label => by
          by_cases hzero : label = 0
          · subst label
            simpa [faceGaugeArity] using
              (groupEqualitySignature (R := R) (d := d))
          by_cases hone : label = 1
          · subst label
            simpa [faceGaugeArity] using
              (groupIdentityPinSignature (R := R) states)
          have htwo : label = 2 := by
            ext
            omega
          subst label
          simpa [faceGaugeArity] using
            (groupOneSignature (R := R) (d := d)))))

/-- The finite language of all supplied face functions, their two
charge gates, equality, the identity pin, and constant one. -/
noncomputable def finiteGroupFaceGaugeLanguage
    [Zero R] [One R]
    (states : Fin d ≃ G)
    (faces : Fin n → GroupFaceFunction G R) :
    SymPlGH.Problem.WeightedLanguage R d where
  signatureCount := n + (n + (n + 3))
  arity := faceGaugeArity faces
  signature := faceGaugeSignature states faces

/-- Canonical label of a face function. -/
def faceGaugeFaceLabel (n : ℕ) (label : Fin n) :
    Fin (n + (n + (n + 3))) :=
  Fin.castAdd _ label

/-- Canonical label of the left gate for one face function. -/
def faceGaugeLeftGateLabel (n : ℕ) (label : Fin n) :
    Fin (n + (n + (n + 3))) :=
  Fin.natAdd n (Fin.castAdd _ label)

/-- Canonical label of the right gate for one face function. -/
def faceGaugeRightGateLabel (n : ℕ) (label : Fin n) :
    Fin (n + (n + (n + 3))) :=
  Fin.natAdd n (Fin.natAdd n (Fin.castAdd 3 label))

/-- Canonical label of binary equality. -/
def faceGaugeEqualityLabel (n : ℕ) :
    Fin (n + (n + (n + 3))) :=
  Fin.natAdd n (Fin.natAdd n (Fin.natAdd n (0 : Fin 3)))

/-- Canonical label of the identity pin. -/
def faceGaugeIdentityPinLabel (n : ℕ) :
    Fin (n + (n + (n + 3))) :=
  Fin.natAdd n (Fin.natAdd n (Fin.natAdd n (1 : Fin 3)))

/-- Canonical label of unary constant one. -/
def faceGaugeOneLabel (n : ℕ) :
    Fin (n + (n + (n + 3))) :=
  Fin.natAdd n (Fin.natAdd n (Fin.natAdd n (2 : Fin 3)))

/-- Face labels come first. -/
@[simp] theorem faceGaugeFaceLabel_val (label : Fin n) :
    (faceGaugeFaceLabel n label).val = label.val := rfl

/-- Left gate labels come after the face labels. -/
@[simp] theorem faceGaugeLeftGateLabel_val (label : Fin n) :
    (faceGaugeLeftGateLabel n label).val = n + label.val := rfl

/-- Right gate labels come after the left gate labels. -/
@[simp] theorem faceGaugeRightGateLabel_val (label : Fin n) :
    (faceGaugeRightGateLabel n label).val = n + n + label.val := by
  simp [faceGaugeRightGateLabel, add_assoc]

/-- The equality label is `3 n`. -/
@[simp] theorem faceGaugeEqualityLabel_val :
    (faceGaugeEqualityLabel n).val = n + n + n := by
  simp [faceGaugeEqualityLabel, add_assoc]

/-- The identity pin label is `3 n + 1`. -/
@[simp] theorem faceGaugeIdentityPinLabel_val :
    (faceGaugeIdentityPinLabel n).val = n + n + n + 1 := by
  simp [faceGaugeIdentityPinLabel, add_assoc]

/-- The one label is `3 n + 2`. -/
@[simp] theorem faceGaugeOneLabel_val :
    (faceGaugeOneLabel n).val = n + n + n + 2 := by
  simp [faceGaugeOneLabel, add_assoc]

/-- In the face gauge language, the face signature with label `label` has arity `(faces
    label).hostArity + 1`. -/
@[simp] theorem finiteGroupFaceGaugeLanguage_arity_face
    [Zero R] [One R]
    (states : Fin d ≃ G)
    (faces : Fin n → GroupFaceFunction G R)
    (label : Fin n) :
    (finiteGroupFaceGaugeLanguage states faces).arity
        (faceGaugeFaceLabel n label) =
      (faces label).hostArity + 1 := by
  simp [finiteGroupFaceGaugeLanguage, faceGaugeArity,
    faceGaugeFaceLabel]

/-- In the face gauge language, the left gate signature with label `label` has arity `(faces
    label).hostArity + 3`. -/
@[simp] theorem finiteGroupFaceGaugeLanguage_arity_left
    [Zero R] [One R]
    (states : Fin d ≃ G)
    (faces : Fin n → GroupFaceFunction G R)
    (label : Fin n) :
    (finiteGroupFaceGaugeLanguage states faces).arity
        (faceGaugeLeftGateLabel n label) =
      (faces label).hostArity + 3 := by
  simp [finiteGroupFaceGaugeLanguage, faceGaugeArity,
    faceGaugeLeftGateLabel]

/-- In the face gauge language, the right gate signature with label `label` has arity `(faces
    label).hostArity + 3`. -/
@[simp] theorem finiteGroupFaceGaugeLanguage_arity_right
    [Zero R] [One R]
    (states : Fin d ≃ G)
    (faces : Fin n → GroupFaceFunction G R)
    (label : Fin n) :
    (finiteGroupFaceGaugeLanguage states faces).arity
        (faceGaugeRightGateLabel n label) =
      (faces label).hostArity + 3 := by
  simp [finiteGroupFaceGaugeLanguage, faceGaugeArity,
    faceGaugeRightGateLabel]

/-- In the face-gauge language, the equality label has arity two. -/
@[simp] theorem finiteGroupFaceGaugeLanguage_arity_equality
    [Zero R] [One R]
    (states : Fin d ≃ G)
    (faces : Fin n → GroupFaceFunction G R) :
    (finiteGroupFaceGaugeLanguage states faces).arity
        (faceGaugeEqualityLabel n) = 2 := by
  simp [finiteGroupFaceGaugeLanguage, faceGaugeArity,
    faceGaugeEqualityLabel]

/-- The identity pin of the face gauge language is unary. -/
@[simp] theorem finiteGroupFaceGaugeLanguage_arity_identityPin
    [Zero R] [One R]
    (states : Fin d ≃ G)
    (faces : Fin n → GroupFaceFunction G R) :
    (finiteGroupFaceGaugeLanguage states faces).arity
        (faceGaugeIdentityPinLabel n) = 1 := by
  simp [finiteGroupFaceGaugeLanguage, faceGaugeArity,
    faceGaugeIdentityPinLabel]

/-- The one label has arity one. -/
@[simp] theorem finiteGroupFaceGaugeLanguage_arity_one
    [Zero R] [One R]
    (states : Fin d ≃ G)
    (faces : Fin n → GroupFaceFunction G R) :
    (finiteGroupFaceGaugeLanguage states faces).arity
        (faceGaugeOneLabel n) = 1 := by
  simp [finiteGroupFaceGaugeLanguage, faceGaugeArity,
    faceGaugeOneLabel]

end SymPlGH.Problem.CSP
