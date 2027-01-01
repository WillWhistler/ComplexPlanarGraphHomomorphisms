module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.PlainFold
public import SymPlGH.Evaluation.Ordinary.Record.Strands.KronRange
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GroupKinds
public import SymPlGH.Evaluation.Ordinary.Record.Strands.OrdinaryParts

/-!
# The family configured by the reader projectors

See Lemmas 17.16 and 17.27.

The readers carry projectors on the Kronecker coordinates of their letters, block-diagonal in the labels
of the coordinates (`LabelDiag`). A family of fibre blocks between operators by position read on the
fibres through the Kronecker embeddings (`projFamily`) has as fibre blocks the fibre blocks of the family
between those operators (`fibreBlkΨ_projFamily`): the Kronecker embedding at fixed outer labels is an
isometry onto the tuples fitting a path between them, and an operator block-diagonal in the labels keeps
that range. The configured family of the compiled expression (`cfgFamily`) is the family between the
projectors of the readers of the group at every guarded role, read at the tags of its references (at the
counit the grade projectors of the tags), the family after the grade projector of its sort input at a
collected block, read at the tag of the reference it carries (`hPlainP_cfgFamily`), and the
family itself at readers and the root. When the readers absorb the projectors of the tags and the grade
projectors, and the plain roles commute with the grade projectors of their sort wires, its blocks evaluate as
the blocks of the family on the closed compiled expression (`absorb_cfgFamily`): the hypothesis `habs` of the
typed parity record evaluation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Matrix LabelProp Strand SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word
  SymPlGH.Evaluation.Ordinary
open scoped BigOperators Kronecker

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

section Fibre

variable {Lt : Type} {F : Alphabet Lt} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Lt → Prop} {reader : ∀ W : Word Lt, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → Lt)

/-- **A family by position block-diagonal in the labels**: its matrices keep the labels of the
Kronecker coordinates. -/
def LabelDiag (G : PosFam (pdim Φ σ)) : Prop :=
  ∀ k x s s', G k x s s' ≠ 0 → coordLabels Φ σ x s = coordLabels Φ σ x s'

/-- The identity family is label-diagonal. -/
theorem labelDiag_one : LabelDiag Φ σ 1 := by
  intro k x s s' h
  by_contra hne
  apply h
  show (1 : Matrix (Fin (pdim Φ σ x)) (Fin (pdim Φ σ x)) ℂ) s s' = 0
  exact Matrix.one_apply_ne fun e => hne (e ▸ rfl)

/-- Label-diagonal families are closed under products. -/
theorem LabelDiag.mul {G H : PosFam (pdim Φ σ)} (hG : LabelDiag Φ σ G) (hH : LabelDiag Φ σ H) :
    LabelDiag Φ σ (G * H) := by
  intro k x s s' h
  have h' : (G k x * H k x) s s' ≠ 0 := h
  rw [Matrix.mul_apply] at h'
  obtain ⟨s'', -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
  exact (hG k x s s'' (left_ne_zero_of_mul hs)).trans (hH k x s'' s' (right_ne_zero_of_mul hs))

/-- A family at one position with label-diagonal entries is label-diagonal. -/
theorem labelDiag_single (m : ℕ) (M : ∀ x, Matrix (Fin (pdim Φ σ x)) (Fin (pdim Φ σ x)) ℂ)
    (hM : ∀ x s s', M x s s' ≠ 0 → coordLabels Φ σ x s = coordLabels Φ σ x s') :
    LabelDiag Φ σ (PosFam.single m M) := by
  intro k x s s' h
  by_cases hk : k = m
  · subst hk
    simp only [PosFam.single, ↓reduceIte] at h
    exact hM x s s' h
  · simp only [PosFam.single, hk, ↓reduceIte] at h
    exact labelDiag_one Φ σ k x s s' h

/-- Label-diagonality is preserved by shifting. -/
theorem LabelDiag.shift {G : PosFam (pdim Φ σ)} (hG : LabelDiag Φ σ G) (m : ℕ) :
    LabelDiag Φ σ (PosFam.shift m G) := fun k => hG (k + m)

/-- **An operator by position block-diagonal in the labels keeps the fitting of every label path.** -/
theorem posOp_fit : ∀ (w : List (Fin n)) (G : PosFam (pdim Φ σ)), LabelDiag Φ σ G →
    ∀ s s', posOp w G s s' ≠ 0 → ∀ p : Path J₀ w, LabelsFit Φ σ w p s ↔ LabelsFit Φ σ w p s'
  | [], _, _, _, _, _, _ => Iff.rfl
  | a :: w, G, hG, (s1, s2), (s1', s2'), h, p => by
    have h' : G 0 a s1 s1' * posOp w (PosFam.shift 1 G) s2 s2' ≠ 0 := h
    have e1 := hG 0 a s1 s1' (left_ne_zero_of_mul h')
    have e2 := posOp_fit w (PosFam.shift 1 G) (hG.shift Φ σ 1) s2 s2' (right_ne_zero_of_mul h') (fun i => p i.succ)
    show (coordLabels Φ σ a s1 = (p 0, p (Fin.succ 0)) ∧ LabelsFit Φ σ w (fun i => p i.succ) s2) ↔
      (coordLabels Φ σ a s1' = (p 0, p (Fin.succ 0)) ∧ LabelsFit Φ σ w (fun i => p i.succ) s2')
    rw [e1, e2]

open Classical in
/-- A label-diagonal position operator commutes with the fitting diagonal. -/
theorem posOp_comm_fit (w : List (Fin n)) (G : PosFam (pdim Φ σ)) (hG : LabelDiag Φ σ G) (a c : J₀) :
    posOp w G * Matrix.diagonal (fun s => if ∃ p : Path J₀ w, p 0 = a ∧ p (Fin.last _) = c ∧ LabelsFit Φ σ w p s
      then (1 : ℂ) else 0) =
      Matrix.diagonal (fun s => if ∃ p : Path J₀ w, p 0 = a ∧ p (Fin.last _) = c ∧ LabelsFit Φ σ w p s
        then (1 : ℂ) else 0) * posOp w G := by
  ext s s'
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : posOp w G s s' = 0
  · rw [h, zero_mul, mul_zero]
  · have hiff : (∃ p : Path J₀ w, p 0 = a ∧ p (Fin.last _) = c ∧ LabelsFit Φ σ w p s) ↔
        (∃ p : Path J₀ w, p 0 = a ∧ p (Fin.last _) = c ∧ LabelsFit Φ σ w p s') :=
      exists_congr fun p => and_congr_right fun _ => and_congr_right fun _ => posOp_fit Φ σ w G hG s s' h p
    rw [if_congr hiff rfl rfl, mul_comm]

/-- A label-diagonal position operator commutes with the Kronecker range projection. -/
theorem kronAt_posOp (w : List (Fin n)) (G : PosFam (pdim Φ σ)) (hG : LabelDiag Φ σ G) (a c : J₀) :
    kronAt Φ σ w a c * (kronAt Φ σ w a c)ᴴ * posOp w G * kronAt Φ σ w a c = posOp w G * kronAt Φ σ w a c := by
  classical
  rw [kronAt_mul_conjTranspose, ← posOp_comm_fit Φ σ w G hG, Matrix.mul_assoc, ← kronAt_mul_conjTranspose,
    Matrix.mul_assoc, kronAt_gram, Matrix.mul_one]

/-- Conjugating a label-diagonal position operator by the Kronecker embedding. -/
theorem kronAt_conj_posOp (w : List (Fin n)) (G : PosFam (pdim Φ σ)) (hG : LabelDiag Φ σ G) (a c : J₀) :
    (kronAt Φ σ w a c)ᴴ * posOp w G * (kronAt Φ σ w a c * (kronAt Φ σ w a c)ᴴ) =
      (kronAt Φ σ w a c)ᴴ * posOp w G := by
  classical
  rw [kronAt_mul_conjTranspose, Matrix.mul_assoc, posOp_comm_fit Φ σ w G hG, ← Matrix.mul_assoc,
    ← kronAt_mul_conjTranspose, ← Matrix.mul_assoc, kronAt_gram, Matrix.one_mul]

variable {A : Type} {inp out : A → List (Fin n)}

/-- The fibre blocks of a family at an atom depend only on the family at that atom. -/
theorem fibreBlkΨ_atom_congr (Ψ Ψ' : ∀ k (a c : J₀), Matrix (Φ.Idx (ofList σ (out k)) a c) (Φ.Idx (ofList σ (inp k)) a c) ℂ)
    (k : A) (h : Ψ' k = Ψ k) : fibreBlkΨ Φ σ Ψ' k = fibreBlkΨ Φ σ Ψ k := by
  funext p q
  ext j i
  simp only [fibreBlkΨ, h]

/-- **A family between operators by position**, read on the fibres through the Kronecker embeddings. -/
def projFamily (Fo Fi : A → PosFam (pdim Φ σ))
    (Ψ : ∀ k (a c : J₀), Matrix (Φ.Idx (ofList σ (out k)) a c) (Φ.Idx (ofList σ (inp k)) a c) ℂ) :
    ∀ k (a c : J₀), Matrix (Φ.Idx (ofList σ (out k)) a c) (Φ.Idx (ofList σ (inp k)) a c) ℂ :=
  fun k a c => (kronAt Φ σ (out k) a c)ᴴ * posOp (out k) (Fo k) * kronAt Φ σ (out k) a c * Ψ k a c *
    (kronAt Φ σ (inp k) a c)ᴴ * posOp (inp k) (Fi k) * kronAt Φ σ (inp k) a c

/-- At an atom whose operators are the identity the family between operators is the family. -/
theorem projFamily_of_one (Fo Fi : A → PosFam (pdim Φ σ))
    (Ψ : ∀ k (a c : J₀), Matrix (Φ.Idx (ofList σ (out k)) a c) (Φ.Idx (ofList σ (inp k)) a c) ℂ) (k : A)
    (ho : Fo k = 1) (hi : Fi k = 1) : projFamily Φ σ Fo Fi Ψ k = Ψ k := by
  funext a c
  simp only [projFamily, ho, hi, posOp_one, Matrix.mul_one, kronAt_gram, Matrix.one_mul]
  rw [Matrix.mul_assoc, kronAt_gram, Matrix.mul_one]

/-- **The fibre blocks of a family between operators by position** are the fibre blocks of the family
between those operators, when they are block-diagonal in the labels. -/
theorem fibreBlkΨ_projFamily (Fo Fi : A → PosFam (pdim Φ σ))
    (Ψ : ∀ k (a c : J₀), Matrix (Φ.Idx (ofList σ (out k)) a c) (Φ.Idx (ofList σ (inp k)) a c) ℂ) (k : A)
    (ho : LabelDiag Φ σ (Fo k)) (hi : LabelDiag Φ σ (Fi k)) (p : Path J₀ (inp k)) (q : Path J₀ (out k)) :
    fibreBlkΨ Φ σ (projFamily Φ σ Fo Fi Ψ) k p q =
      posOp (out k) (Fo k) * fibreBlkΨ Φ σ Ψ k p q * posOp (inp k) (Fi k) := by
  classical
  set a := p 0
  set c := p (Fin.last _)
  set Ko := kronAt Φ σ (out k) a c
  set Ki := kronAt Φ σ (inp k) a c
  set Po := posOp (out k) (Fo k)
  set Pi := posOp (inp k) (Fi k)
  have hX : Ko * projFamily Φ σ Fo Fi Ψ k a c * Kiᴴ = Po * (Ko * Ψ k a c * Kiᴴ) * Pi := by
    have e1 : Ko * projFamily Φ σ Fo Fi Ψ k a c * Kiᴴ =
        (Ko * Koᴴ * Po * Ko) * Ψ k a c * (Kiᴴ * Pi * (Ki * Kiᴴ)) := by
      simp only [projFamily, Ko, Ki, Po, Pi, Matrix.mul_assoc]
    rw [e1, kronAt_posOp Φ σ (out k) (Fo k) ho a c, kronAt_conj_posOp Φ σ (inp k) (Fi k) hi a c]
    simp only [Matrix.mul_assoc]
    rfl
  set X := Ko * Ψ k a c * Kiᴴ with hXdef
  have hF : fibreBlkΨ Φ σ Ψ k p q =
      Matrix.of fun j' i' => if LabelsFit Φ σ _ q j' ∧ LabelsFit Φ σ _ p i' then X j' i' else 0 := rfl
  ext j i
  show (if LabelsFit Φ σ _ q j ∧ LabelsFit Φ σ _ p i then (Ko * projFamily Φ σ Fo Fi Ψ k a c * Kiᴴ) j i else 0) =
    (Po * fibreBlkΨ Φ σ Ψ k p q * Pi) j i
  rw [hX, hF]
  simp only [Matrix.mul_apply, Matrix.of_apply]
  split_ifs with hfit
  · refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j' _ => ?_
    by_cases hPo : Po j j' = 0
    · simp [hPo]
    by_cases hPi : Pi i' i = 0
    · simp [hPi]
    have h1 := (posOp_fit Φ σ (out k) (Fo k) ho j j' hPo q).1 hfit.1
    have h2 := (posOp_fit Φ σ (inp k) (Fi k) hi i' i hPi p).2 hfit.2
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2⟩)]
  · symm
    refine Finset.sum_eq_zero fun i' _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun j' _ => ?_
    by_cases hPo : Po j j' = 0
    · simp [hPo]
    by_cases hPi : Pi i' i = 0
    · simp [hPi]
    have hn : ¬ (LabelsFit Φ σ _ q j' ∧ LabelsFit Φ σ _ p i') := fun hc =>
      hfit ⟨(posOp_fit Φ σ (out k) (Fo k) ho j j' hPo q).2 hc.1, (posOp_fit Φ σ (inp k) (Fi k) hi i' i hPi p).1 hc.2⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false hn), mul_zero, zero_mul]

end Fibre

namespace Ribbon

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)

/-- The tag of the `m`-th reference of a configuration (the third for `m ≥ 2`). -/
def refIdxTag (τ : TagRefs) : ℕ → ℕ
  | 0 => τ.1.2
  | 1 => τ.2.1.2
  | _ => τ.2.2.2

/-- A guarded role has at most three sort ports. -/
theorem sortPorts_total (k : CompiledRole N W) (hk : isPlain k = false) :
    nIn k + (sortPorts (k.output ρ.words)).length ≤ 3 := by
  cases k <;> simp_all [isPlain, nIn, sortPorts, CompiledRole.input, CompiledRole.output, List.zipIdx]

/-- The tag index of a taken reference. -/
theorem takeRefs_refIdxTag (l : List TagRef) (hl : l.length ≤ 3) (m : ℕ) (hm : m < l.length) :
    refIdxTag (takeRefs l) m = (l[m]'hm).2 := by
  rcases l with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, l⟩⟩⟩
  · exact absurd hm (by simp)
  · obtain rfl : m = 0 := by simpa using hm
    rfl
  · simp only [List.length_cons, List.length_nil] at hm
    interval_cases m <;> rfl
  · have : l = [] := List.eq_nil_of_length_eq_zero (by simp at hl; omega)
    subst this
    simp only [List.length_cons, List.length_nil] at hm
    interval_cases m <;> rfl

/-- **The tags of the references of a guarded role**: its `m`-th sort port reads the tag of the reader of
that port, those of its input ports just before it and those of its output ports just after it. -/
theorem refIdxTag_stdConfig (k : CompiledRole N W) (hk : isPlain k = false) (inR : List TagRef) (tt m : ℕ)
    (hm : m < nIn k + (sortPorts (k.output ρ.words)).length) :
    refIdxTag ((stdConfig ρ.words).refs k inR tt) m = if m < nIn k then tt - nIn k + m else tt + (m - nIn k) := by
  have hl3 := sortPorts_total ρ k hk
  show refIdxTag (takeRefs ((plainIdx k).map (fun i => inR.getD i (false, 0)) ++
    (backIdx k).map (fun j => (false, tt - nIn k + j)) ++ (fwdIdx ρ.words k).map (fun j => (false, tt + j)))) m = _
  simp only [plainIdx, backIdx, fwdIdx, hk, Bool.false_eq_true, ↓reduceIte, List.map_nil, List.nil_append]
  rw [takeRefs_refIdxTag _ (by simpa using hl3) m (by simpa using hm)]
  split_ifs with h
  · rw [List.getElem_append_left (by simpa using h)]
    simp
  · rw [List.getElem_append_right (by simp; omega)]
    simp

variable {Lt : Type} {F : Alphabet Lt} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Lt → Prop} {reader : ∀ W : Word Lt, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (σL : Fin T.letters → Lt)
  (P Pg : ∀ x : Fin T.letters, ℕ → Matrix (Fin (pdim Φ σL x)) (Fin (pdim Φ σL x)) ℂ)

/-- The projectors of the input readers of an atom: at a guarded role those its input sort ports are read between
(`roleProj`) at the tags of its references, at a plain role the grade projector of its sort input at the tag of the
reference it carries, and the identity elsewhere. -/
def inProj (a : RefAtom (withReaders T.signature)) : PosFam (pdim Φ σL) :=
  Fin.addCases (motive := fun _ => PosFam (pdim Φ σL))
    (fun c => if isGuardedRole (roleOf c) then
      portProj (roleProj P Pg (roleOf c)) (portReaders (W := W) (roleOf c).input) (refIdxTag a.2)
      else if isPlain (roleOf c) then portProj Pg (portReaders (W := W) (roleOf c).input) (refIdxTag a.2) else 1)
    (fun _ => 1) a.1

/-- The projectors of the output readers of an atom. -/
def outProj (a : RefAtom (withReaders T.signature)) : PosFam (pdim Φ σL) :=
  Fin.addCases (motive := fun _ => PosFam (pdim Φ σL))
    (fun c => if isGuardedRole (roleOf c) then
      portProj (roleProj P Pg (roleOf c)) (portReaders (W := W) ((roleOf c).output ρ.words))
        (fun j => refIdxTag a.2 (nIn (roleOf c) + j)) else 1)
    (fun _ => 1) a.1

/-- **The family configured by the reader projectors**: at a guarded role the family between the
projectors of the readers of its group at the tags of its references (the grade projectors at the input of the
counit), at a plain role the family after the grade projector of its sort input at the tag of the reference it
carries, elsewhere the family. -/
def cfgFamily (Ψ : ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
      Matrix (Φ.Idx (ofList σL ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList σL ((withReaders T.signature).input a.1)) b c) ℂ) :
    ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
      Matrix (Φ.Idx (ofList σL ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList σL ((withReaders T.signature).input a.1)) b c) ℂ :=
  projFamily Φ σL (outProj ρ roleOf Φ σL P Pg) (inProj roleOf Φ σL P Pg) Ψ

variable (hP : ∀ x t s s', P x t s s' ≠ 0 → coordLabels Φ σL x s = coordLabels Φ σL x s')
  (hPg : ∀ x t s s', Pg x t s s' ≠ 0 → coordLabels Φ σL x s = coordLabels Φ σL x s')

include hP in
/-- The port projections are label-diagonal. -/
theorem labelDiag_portProj : ∀ (Ls : List (Layer N W)) (tg : ℕ → ℕ), LabelDiag Φ σL (portProj P Ls tg)
  | [], _ => labelDiag_one Φ σL
  | ℓ :: Ls, _ => (labelDiag_single Φ σL ℓ.pos _ fun x s s' h => hP x _ s s' h).mul Φ σL
      (labelDiag_portProj Ls _)

include hP hPg in
/-- The projectors every role is read between keep the labels. -/
theorem roleProj_labels (k : CompiledRole N W) :
    ∀ x t s s', roleProj P Pg k x t s s' ≠ 0 → coordLabels Φ σL x s = coordLabels Φ σL x s' :=
  roleProj_rec P Pg (Q := fun P' => ∀ x t s s', P' x t s s' ≠ 0 → coordLabels Φ σL x s = coordLabels Φ σL x s') hP
    hPg k

include hP hPg in
/-- The input projections are label-diagonal. -/
theorem labelDiag_inProj (a : RefAtom (withReaders T.signature)) : LabelDiag Φ σL (inProj roleOf Φ σL P Pg a) := by
  obtain ⟨i, r⟩ := a
  cases i using Fin.addCases with
  | left c =>
    simp only [inProj, Fin.addCases_left]
    split_ifs
    · exact labelDiag_portProj Φ σL _ (roleProj_labels Φ σL P Pg hP hPg _) _ _
    · exact labelDiag_portProj Φ σL Pg hPg _ _
    · exact labelDiag_one Φ σL
  | right x =>
    simp only [inProj, Fin.addCases_right]
    exact labelDiag_one Φ σL

include hP hPg in
/-- The output projections are label-diagonal. -/
theorem labelDiag_outProj (a : RefAtom (withReaders T.signature)) :
    LabelDiag Φ σL (outProj ρ roleOf Φ σL P Pg a) := by
  unfold outProj
  refine Fin.addCases (motive := fun i => LabelDiag Φ σL (Fin.addCases (motive := fun _ => PosFam (pdim Φ σL))
    (fun c => if isGuardedRole (roleOf c) then
      portProj (roleProj P Pg (roleOf c)) (portReaders (W := W) ((roleOf c).output ρ.words))
        (fun j => refIdxTag a.2 (nIn (roleOf c) + j)) else 1)
    (fun _ => 1) i)) (fun c => ?_) (fun x => ?_) a.1
  · rw [Fin.addCases_left]
    split_ifs
    · exact labelDiag_portProj Φ σL _ (roleProj_labels Φ σL P Pg hP hPg _) _ _
    · exact labelDiag_one Φ σL
  · rw [Fin.addCases_right]
    exact labelDiag_one Φ σL

variable (Ψ : ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
      Matrix (Φ.Idx (ofList σL ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList σL ((withReaders T.signature).input a.1)) b c) ℂ)

/-- **At a reader the configured family is the family.** -/
theorem cfgFamily_reader (x : Fin T.letters) (r : TagRefs) :
    cfgFamily ρ roleOf Φ σL P Pg Ψ (Fin.natAdd T.signature.coupons x, r) = Ψ (Fin.natAdd T.signature.coupons x, r) :=
  projFamily_of_one Φ σL _ _ Ψ _ (by simp [outProj]) (by simp [inProj])

/-- **At a role without configuration the configured family is the family**: neither guarded nor plain, the root. -/
theorem cfgFamily_unguarded (c : Fin T.signature.coupons)
    (hc : (isGuardedRole (roleOf c) || isPlain (roleOf c)) = false) (r : TagRefs) :
    cfgFamily ρ roleOf Φ σL P Pg Ψ (Fin.castAdd T.letters c, r) = Ψ (Fin.castAdd T.letters c, r) := by
  obtain ⟨hg, hp⟩ := Bool.or_eq_false_iff.1 hc
  exact projFamily_of_one Φ σL _ _ Ψ _ (by simp [outProj, hg]) (by simp [inProj, hg, hp])

include hP hPg in
/-- **A guarded role of the compiled expression is its block between the projectors of the readers of
its group.** -/
theorem hRoleP_cfgFamily (hinj : ∀ k, roleOf (ρ.coupon k) = k) (k : CompiledRole N W)
    (hk : isGuardedRole k = true) :
    HRoleP ρ (roleProj P Pg k) (stdConfig ρ.words) (fibreBlkΨ Φ σL Ψ) (fibreBlkΨ Φ σL (cfgFamily ρ roleOf Φ σL P Pg Ψ))
      k := by
  intro inR tt p q _ _
  have hpl : isPlain k = false := by cases k <;> simp_all [isPlain, isGuardedRole]
  have hlen := sortPorts_total ρ k hpl
  rw [cfgFamily, fibreBlkΨ_projFamily Φ σL _ _ Ψ _ (labelDiag_outProj ρ roleOf Φ σL P Pg hP hPg _)
    (labelDiag_inProj roleOf Φ σL P Pg hP hPg _)]
  have ho : outProj ρ roleOf Φ σL P Pg (Fin.castAdd T.letters (ρ.coupon k), (stdConfig ρ.words).refs k inR tt) =
      portProj (roleProj P Pg k) (portReaders (W := W) (k.output ρ.words)) (fun j => tt + j) := by
    simp only [outProj, Fin.addCases_left, hinj, hk, ↓reduceIte]
    refine portProj_congr (roleProj P Pg k) _ fun j hj => ?_
    rw [portReaders, List.length_map] at hj
    rw [refIdxTag_stdConfig ρ k hpl inR tt _ (by omega), ite_eq_right_of_eq_false _ _ (eq_false (show ¬ (nIn k + j < nIn k) by omega))]
    congr 1
    omega
  have hi : inProj roleOf Φ σL P Pg (Fin.castAdd T.letters (ρ.coupon k), (stdConfig ρ.words).refs k inR tt) =
      portProj (roleProj P Pg k) (portReaders (W := W) k.input) (fun m => tt - nIn k + m) := by
    simp only [inProj, Fin.addCases_left, hinj, hk, ↓reduceIte]
    refine portProj_congr (roleProj P Pg k) _ fun m hm => ?_
    rw [portReaders, List.length_map] at hm
    have hm' : m < nIn k := hm
    rw [refIdxTag_stdConfig ρ k hpl inR tt _ (by omega), ite_eq_left_of_eq_true _ _ (eq_true hm')]
  rw [ho, hi]

/-- A plain role has at most one sort port on its input. -/
theorem plain_in_ports (k : CompiledRole N W) (hk : isPlain k = true) : (sortPorts k.input).length ≤ 1 := by
  rcases plain_cases k hk with ⟨ℓ, ℓ', rfl⟩ | ⟨w, rfl⟩ <;> simp [sortPorts, CompiledRole.input]

include hP hPg in
/-- **A plain role of the compiled expression is its block after the grade projector of its sort input**, at the tag
of the reference it carries. -/
theorem hPlainP_cfgFamily (hinj : ∀ k, roleOf (ρ.coupon k) = k) (k : CompiledRole N W) (hk : isPlain k = true) :
    HPlainP ρ Pg (fibreBlkΨ Φ σL Ψ) (fibreBlkΨ Φ σL (cfgFamily ρ roleOf Φ σL P Pg Ψ)) k := by
  intro inR tt p q _ _
  have hg : isGuardedRole k = false := by cases k <;> simp_all [isPlain, isGuardedRole]
  rw [cfgFamily, fibreBlkΨ_projFamily Φ σL _ _ Ψ _ (labelDiag_outProj ρ roleOf Φ σL P Pg hP hPg _)
    (labelDiag_inProj roleOf Φ σL P Pg hP hPg _)]
  have ho : outProj ρ roleOf Φ σL P Pg (Fin.castAdd T.letters (ρ.coupon k), (stdConfig ρ.words).refs k inR tt) = 1 := by
    simp only [outProj, Fin.addCases_left, hinj, hg, Bool.false_eq_true, ↓reduceIte]
  have hi : inProj roleOf Φ σL P Pg (Fin.castAdd T.letters (ρ.coupon k), (stdConfig ρ.words).refs k inR tt) =
      portProj Pg (portReaders (W := W) k.input) (fun _ => ((stdConfig ρ.words).refs k inR tt).1.2) := by
    simp only [inProj, Fin.addCases_left, hinj, hg, hk, Bool.false_eq_true, ↓reduceIte]
    refine portProj_congr Pg _ fun m hm => ?_
    have h1 := plain_in_ports k hk
    rw [portReaders, List.length_map] at hm
    obtain rfl : m = 0 := by omega
    rfl
  rw [ho, hi, posOp_one, Matrix.one_mul]

include hP hPg in
/-- **The configured blocks of the compiled expression evaluate as the blocks** (Lemma 17.27): when the
readers absorb the projectors of the tags and the grade projectors, and every plain role commutes with the grade
projector of its sort wire, the fibre blocks of the family configured by the reader projectors evaluate on the closed
compiled expression as those of the family. -/
theorem absorb_cfgFamily (hinj : ∀ k, roleOf (ρ.coupon k) = k)
    (hR : ReaderAbsorbs P (fibreBlkΨ Φ σL Ψ)) (hRg : ReaderAbsorbs Pg (fibreBlkΨ Φ σL Ψ))
    (hcomm : ∀ k, isPlain k = true → PlainComm ρ Pg (fibreBlkΨ Φ σL Ψ) k) (groups : List (Group N W))
    (hkind : ∀ g ∈ groups, GroupKind g)
    (hfit : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some []) (x : J₀) :
    lvalB (fibreBlkΨ Φ σL (cfgFamily ρ roleOf Φ σL P Pg Ψ)) (compiledRefExpr ρ (stdConfig ρ.words) groups)
        (atLabel x, ()) (atLabel x, ()) =
      lvalB (fibreBlkΨ Φ σL Ψ) (compiledRefExpr ρ (stdConfig ρ.words) groups) (atLabel x, ()) (atLabel x, ()) := by
  refine congrFun (congrFun (lvalB_plain_compiled ρ P Pg hR hRg (fun x t => ?_) ?_ groups
    (fun g hg => ?_) hfit) _) _
  · exact fibreBlkΨ_atom_congr Φ σL _ _ _ (cfgFamily_reader ρ roleOf Φ σL P Pg Ψ x _)
  · exact fibreBlkΨ_atom_congr Φ σL _ _ _ (cfgFamily_unguarded ρ roleOf Φ σL P Pg Ψ _ (by rw [hinj]; rfl) _)
  · have hk := hkind g hg
    cases g with
    | guarded pos k => exact ⟨hk, hRoleP_cfgFamily ρ roleOf Φ σL P Pg hP hPg Ψ hinj k hk⟩
    | plain pos k => exact ⟨hk, hPlainP_cfgFamily ρ roleOf Φ σL P Pg hP hPg Ψ hinj k hk, hcomm k hk⟩

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
