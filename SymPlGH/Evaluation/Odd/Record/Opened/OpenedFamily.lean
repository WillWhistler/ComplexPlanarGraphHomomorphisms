module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCode
public import SymPlGH.Evaluation.Odd.Codes.FrobCodeFamilySum
public import SymPlGH.Evaluation.Odd.Codes.FrobCarrierTensor
public import SymPlGH.Evaluation.Odd.Structure.LiteralBraids
public import SymPlGH.Core.RestrictedProbePassageLaw
public import SymPlGH.Core.SupportedCarrierWordPassage
public import SymPlGH.Evaluation.Odd.Record.FrobNewCodes
public import SymPlGH.Evaluation.Odd.Codes.FrobDiagAlgebraic

/-!
# The new codes of the verification component as one family of codes of (Section 13)

Section 15 (the bundles have actual half-passages through `V` and `V^v`, with the source identification, and
actual mutual symmetries, including with the old codes, and satisfy the braid relations and the half-braid through `V`
and `V^v`; the crossing is the restriction to the realisation of the second object of the passage of the first through
the physical word; braided commutativity), Lemma 15.16 (`c_(Y,X) c_(X,Y) = 1`; every crossing intertwines the
passages through `W` and `W^v`), Lemma 15.17 (the old codes, the grade code, `Z` and `J`, an even family of codes),
Lemmas 13.19 and 13.28.

A new code passes an opened word by the inverses of the passages of the outer codes through it at the two pins and by
its half-passages at the letters (`OpenedCode.cable`). The crossing of a new code through another is the restriction
of its passage through the opened word of the other to the range of the other (`newCross`, Lemma 15.17). For a family
of new codes with the cross laws (`CrossLaws`: every passage of a code through an opened word keeps the range and the
projection of the code realized there and is natural for its half-passages; the crossings are symmetric, Lemma 15.16;
the self-crossings fix the coproducts, Lemma 15.17), the codes with these crossings are a family of
codes of Lemma 13.28 (`newFamily`), and the outer codes cross them by the restrictions of their passages (`newMixed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

/-! ## The passage laws on a kept range of the carrier -/

/-- **The passage laws restrict to a range of the carrier kept by the passage.** -/
theorem _root_.SymPlGH.Evaluation.Odd.Codes.FrobPassLaws.restrictCarrier {K : FrobCode} {Y Z : Type} [Fintype Y]
    [DecidableEq Y] [Fintype Z] [DecidableEq Z] {T : Matrix (Y × K.H) (K.H × Y) ℂ} (h : FrobPassLaws K T)
    (J : Matrix Y Z ℂ) (iso : Jᴴ * J = 1)
    (keep : T * ((1 : Matrix K.H K.H ℂ) ⊗ₖ (J * Jᴴ)) = ((J * Jᴴ) ⊗ₖ (1 : Matrix K.H K.H ℂ)) * T) :
    FrobPassLaws K (restrictProbePassage J T) where
  iso := (restrictProbePassage_unitary_of_projection T J iso h.iso keep).1
  coiso := (restrictProbePassage_unitary_of_projection T J iso h.iso keep).2
  support := MatrixPassNatural.restrictProbe h.support J
  mul := by
    have n := MatrixPassNatural.restrictProbe h.mul J
    rwa [restrictProbePassage_successive J T T (restrictProbePassage_block_slide_of_projection T J iso keep)] at n
  unit := by
    have n := MatrixPassNatural.restrictProbe h.unit J
    have e : restrictProbePassage J (unitCarrierPassage (H := Y)) = unitCarrierPassage (H := Z) := by
      ext ⟨z, u⟩ ⟨u', z'⟩
      change (Jᴴ * passageBlock (unitCarrierPassage (H := Y)) u u' * J) z z' = _
      have hb : passageBlock (unitCarrierPassage (H := Y)) u u' = 1 := by
        ext y y'
        simp [passageBlock, unitCarrierPassage, Matrix.one_apply]
      rw [hb, Matrix.mul_one, iso]
      simp [unitCarrierPassage, Matrix.one_apply]
    rwa [e] at n

/-- **A passage slides through an isometry of its carrier onto its restriction** when it keeps the range. -/
theorem slide_of_keep {K Y Z : Type} [Fintype K] [DecidableEq K] [Fintype Y] [DecidableEq Y] [Fintype Z]
    [DecidableEq Z] (T : Matrix (Y × K) (K × Y) ℂ) (J : Matrix Y Z ℂ) (iso : Jᴴ * J = 1)
    (keep : T * ((1 : Matrix K K ℂ) ⊗ₖ (J * Jᴴ)) = ((J * Jᴴ) ⊗ₖ (1 : Matrix K K ℂ)) * T) :
    T * ((1 : Matrix K K ℂ) ⊗ₖ J) = (J ⊗ₖ (1 : Matrix K K ℂ)) * restrictProbePassage J T := by
  have e1 : (1 : Matrix K K ℂ) ⊗ₖ J = ((1 : Matrix K K ℂ) ⊗ₖ (J * Jᴴ)) * ((1 : Matrix K K ℂ) ⊗ₖ J) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc, iso, Matrix.mul_one]
  have e2 : (J * Jᴴ) ⊗ₖ (1 : Matrix K K ℂ) = (J ⊗ₖ (1 : Matrix K K ℂ)) * (Jᴴ ⊗ₖ (1 : Matrix K K ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [e1, ← Matrix.mul_assoc, keep, e2, restrictProbePassage_eq_kron]
  simp only [Matrix.mul_assoc]

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

/-- **A crossing natural for the passages through every letter of a word is natural for the passages through the
word** (Lemma 13.28, cabling). -/
theorem listCable_braid {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (C : Matrix (B × A) (A × B) ℂ) (f : Fin (Charged.dLetters period) → Matrix (Fin q × A) (A × Fin q) ℂ)
    (g : Fin (Charged.dLetters period) → Matrix (Fin q × B) (B × Fin q) ℂ) :
    ∀ w : List (Fin (Charged.dLetters period)), (∀ a ∈ w, ProbeHalfBraid C (f a) (g a)) →
      ProbeHalfBraid C (listCable f w) (listCable g w)
  | [], _ => probeHalfBraid_self_literal_literal C
  | a :: w, h => (h a List.mem_cons_self).successiveCarrier
      (listCable_braid C f g w fun b hb => h b (List.mem_cons_of_mem a hb))

/-! ## A new code passing an opened word -/

namespace OpenedCode

variable (O : OpenedCode S)

/-- The half-passage of the code through the right carrier of a grade: at the kept grades the half-passage, the
literal exchange at the other grades. -/
def passV' (m : ℕ) : Matrix (Fin q × O.code.H) (O.code.H × Fin q) ℂ :=
  if h : Charged.IsKeptGrade period m then O.passV ⟨m, h⟩ else coordinateCodeExchange (D := O.code.H) (X := Fin q)

/-- The half-passage of the code through the left carrier of a grade. -/
def passW' (m : ℕ) : Matrix (Fin q × O.code.H) (O.code.H × Fin q) ℂ :=
  if h : Charged.IsKeptGrade period m then O.passW ⟨m, h⟩ else coordinateCodeExchange (D := O.code.H) (X := Fin q)

/-- The passage `passV'` at level `m` satisfies the Frobenius passage laws. -/
theorem passV'_laws (m : ℕ) : FrobPassLaws O.code (O.passV' m) := by
  unfold passV'
  split
  · exact O.passV_laws _
  · exact FrobPassLaws.literal O.code (Fin q)

/-- The passage `passW'` at level `m` satisfies the Frobenius passage laws. -/
theorem passW'_laws (m : ℕ) : FrobPassLaws O.code (O.passW' m) := by
  unfold passW'
  split
  · exact O.passW_laws _
  · exact FrobPassLaws.literal O.code (Fin q)

/-- **The passage of the code through a degree letter**: its half-passage through the carrier of the charged letter. -/
def letterPass (a : Fin (Charged.dLetters period)) : Matrix (Fin q × O.code.H) (O.code.H × Fin q) ℂ :=
  chargedSel period O.passV' O.passW' (Charged.chargeOf period a)

/-- The passage of the code through every letter satisfies the Frobenius passage laws. -/
theorem letterPass_laws (a : Fin (Charged.dLetters period)) : FrobPassLaws O.code (O.letterPass a) := by
  unfold letterPass chargedSel
  split
  · exact O.passV'_laws _
  · exact O.passW'_laws _

/-- At a letter of charge `±1` the passage is the half-passage of the code. -/
theorem letterPass_kept (a : Fin (Charged.dLetters period)) (ha : Charged.IsKeptD period a) :
    O.letterPass a = Charged.keptSel period O.passV O.passW (Charged.chargeOf period a) ha := by
  unfold letterPass chargedSel
  rw [Charged.chargedSel_eq_keptSel]
  have hV : (fun m : Charged.KeptGrade period => O.passV' m.1) = O.passV := funext fun m => dite_eq_left m.2
  have hW : (fun m : Charged.KeptGrade period => O.passW' m.1) = O.passW := funext fun m => dite_eq_left m.2
  rw [hV, hW]

/-- **The passage of the code through a word of charged letters**: successive passages through its letters. -/
abbrev wordCable (w : List (Fin (Charged.dLetters period))) :
    Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q) w × O.code.H)
      (O.code.H × WordIdx (fun _ : Fin (Charged.dLetters period) => q) w) ℂ :=
  listCable O.letterPass w

/-- The word cable of every word satisfies the Frobenius passage laws. -/
theorem wordCable_laws : ∀ w : List (Fin (Charged.dLetters period)), FrobPassLaws O.code (O.wordCable w)
  | [] => FrobPassLaws.literal O.code Unit
  | a :: w => (O.letterPass_laws a).successiveCarrier (wordCable_laws w)

/-- **The passage of the code through an opened word** (Lemma 15.17): the inverses of the passages of the two outer
codes through the code at the pins, then the word. -/
def cable (w : List (Fin (Charged.dLetters period))) :
    Matrix (openedIdx S w × O.code.H) (O.code.H × openedIdx S w) ℂ :=
  successiveCarrierPassage (successiveCarrierPassage (oldMix S O.code O.word O.emb false)ᴴ
    (oldMix S O.code O.word O.emb true)ᴴ) (O.wordCable w)

/-- The cable of every word satisfies the Frobenius passage laws. -/
theorem cable_laws (w : List (Fin (Charged.dLetters period))) : FrobPassLaws O.code (O.cable w) :=
  ((O.mix_laws_adj false).successiveCarrier (O.mix_laws_adj true)).successiveCarrier (O.wordCable_laws w)

end OpenedCode

/-! ## The crossings of the new codes and their laws -/

/-- **The crossing of a new code through another** (Section 15: the restriction to the realisation of the second
object of the passage of the first through the physical word). -/
def newCross (Os Ot : OpenedCode S) : Matrix (Ot.code.H × Os.code.H) (Os.code.H × Ot.code.H) ℂ :=
  restrictProbePassage Ot.emb (Os.cable Ot.word)

/-- **The cross laws of a family of new codes** (for Lemma 15.17): the passage of every code through the
opened word of every code keeps its range and its projection and is natural for its half-passages at the letters
(`natE`, `natProgram`, `natPass`); the crossings are symmetric (`symm`, `c_(Y,X) c_(X,Y) = 1` on the ranges); the
self-crossing of every code fixes its coproduct (`comm`, braided commutativity). -/
structure CrossLaws {τ : Type} (Dt : τ → OpenedCode S) : Prop where
  natE : ∀ s t (b b' : (Dt s).code.H), passageBlock ((Dt s).cable (Dt t).word) b b' * ((Dt t).emb * (Dt t).embᴴ) =
    ((Dt t).emb * (Dt t).embᴴ) * passageBlock ((Dt s).cable (Dt t).word) b b'
  natProgram : ∀ s t (b b' : (Dt s).code.H), passageBlock ((Dt s).cable (Dt t).word) b b' *
      ((Dt t).emb * (Dt t).code.P * (Dt t).embᴴ) =
    ((Dt t).emb * (Dt t).code.P * (Dt t).embᴴ) * passageBlock ((Dt s).cable (Dt t).word) b b'
  natPass : ∀ s t a (ha : Charged.IsKeptD period a) (b b' : (Dt s).code.H),
    passageBlock (successiveCarrierPassage ((Dt s).letterPass a) ((Dt s).cable (Dt t).word)) b b' *
        (Dt t).passA a ha =
      (Dt t).passA a ha * passageBlock (successiveCarrierPassage ((Dt s).cable (Dt t).word) ((Dt s).letterPass a)) b b'
  symm : ∀ s t, newCross (Dt t) (Dt s) * ((Dt t).code.P ⊗ₖ (Dt s).code.P) =
    (newCross (Dt s) (Dt t))ᴴ * ((Dt t).code.P ⊗ₖ (Dt s).code.P)
  comm : ∀ s, newCross (Dt s) (Dt s) * ((Dt s).code.m)ᴴ = ((Dt s).code.m)ᴴ

/-- The passage of an outer code through a word of charged letters is the cable of its passages through the letters. -/
theorem oldWordCarrier_pass (o : Bool) : ∀ w : List (Fin (Charged.dLetters period)),
    (oldWordCarrier S w).pass o = listCable (fun a => (chargedDCarrier period S.V S.W a).pass o) w
  | [] => rfl
  | a :: w => by
    show successiveCarrierPassage _ ((oldWordCarrier S w).pass o) = _
    rw [oldWordCarrier_pass o w]
    rfl

/-- The passage of an outer code through a new code is the restriction of its passage through the opened word. -/
theorem oldMix_eq_restrict (O : OpenedCode S) (o : Bool) :
    oldMix S O.code O.word O.emb o = restrictProbePassage O.emb ((oldCarrier S O.word).pass o) := by
  rw [← O.codeCarrier_pass]
  rfl

/-! ## Algebraic entries -/

/-- A successive passage of passages with algebraic entries has algebraic entries. -/
theorem successiveCarrierPassage_algebraic' {K X Y : Type} [Fintype K] [Fintype X] [Fintype Y]
    {A : Matrix (X × K) (K × X) ℂ} {B : Matrix (Y × K) (K × Y) ℂ} (hA : ∀ i j, IsAlgebraic ℚ (A i j))
    (hB : ∀ i j, IsAlgebraic ℚ (B i j)) : ∀ i j, IsAlgebraic ℚ (successiveCarrierPassage A B i j) :=
  AlgEntries.conjTranspose
    (successiveCablePassage_algebraic (AlgEntries.conjTranspose hA) (AlgEntries.conjTranspose hB))

/-- Every entry of the coordinate code exchange is algebraic over `ℚ`. -/
theorem literal_algebraic' {K X : Type} [DecidableEq K] [DecidableEq X] :
    ∀ i j, IsAlgebraic ℚ (coordinateCodeExchange (D := K) (X := X) i j) := fun i j => by
  unfold coordinateCodeExchange
  rw [Matrix.submatrix_apply]
  exact AlgEntries.one _ _

/-- The list cable of algebraic letter passages has algebraic entries. -/
theorem listCable_algebraic {K : Type} [Fintype K] [DecidableEq K]
    {f : Fin (Charged.dLetters period) → Matrix (Fin q × K) (K × Fin q) ℂ} (hf : ∀ a i j, IsAlgebraic ℚ (f a i j)) :
    ∀ w i j, IsAlgebraic ℚ (listCable f w i j)
  | [] => literal_algebraic'
  | a :: w => successiveCarrierPassage_algebraic' (hf a) (listCable_algebraic hf w)

/-- The passages of an outer code through an opened word have algebraic entries. -/
theorem oldCable_algebraic (o : Bool) (w : List (Fin (Charged.dLetters period))) :
    ∀ i j, IsAlgebraic ℚ (oldCable S o w i j) := by
  show ∀ i j, IsAlgebraic ℚ (successiveCarrierPassage (successiveCarrierPassage (S.outer.cross o false)
    (S.outer.cross o true)) ((oldWordCarrier S w).pass o) i j)
  rw [oldWordCarrier_pass]
  refine successiveCarrierPassage_algebraic' (successiveCarrierPassage_algebraic' (outer_cross_algebraic S o false)
    (outer_cross_algebraic S o true)) (listCable_algebraic (fun a i j => ?_) w)
  unfold chargedDCarrier chargedCarrier
  split
  · exact outerV_toFrob_algebraic S _ o i j
  · exact outerW_toFrob_algebraic S _ o i j

namespace OpenedCode

variable (O : OpenedCode S)

/-- **The passages of an outer code through a new code have algebraic entries.** -/
theorem oldMix_algebraic (o : Bool) : ∀ i j, IsAlgebraic ℚ (oldMix S O.code O.word O.emb o i j) :=
  AlgEntries.mul (AlgEntries.mul (AlgEntries.conjTranspose (AlgEntries.kronecker O.embAlgebraic AlgEntries.one))
    (oldCable_algebraic o O.word)) (AlgEntries.kronecker AlgEntries.one O.embAlgebraic)

/-- Every entry of the letter passage is algebraic over `ℚ`. -/
theorem letterPass_algebraic (a : Fin (Charged.dLetters period)) : ∀ i j, IsAlgebraic ℚ (O.letterPass a i j) := by
  unfold letterPass chargedSel passV' passW'
  split <;> split
  · exact O.passV_algebraic _
  · exact literal_algebraic'
  · exact O.passW_algebraic _
  · exact literal_algebraic'

/-- Every entry of the cable of a word is algebraic over `ℚ`. -/
theorem cable_algebraic (w : List (Fin (Charged.dLetters period))) : ∀ i j, IsAlgebraic ℚ (O.cable w i j) :=
  successiveCarrierPassage_algebraic' (successiveCarrierPassage_algebraic'
    (AlgEntries.conjTranspose (O.oldMix_algebraic false)) (AlgEntries.conjTranspose (O.oldMix_algebraic true)))
    (listCable_algebraic O.letterPass_algebraic w)

end OpenedCode

/-- **The crossings of the new codes have algebraic entries** (for Lemma 15.17). -/
theorem newCross_algebraic (Os Ot : OpenedCode S) : ∀ i j, IsAlgebraic ℚ (newCross Os Ot i j) := by
  unfold newCross
  rw [restrictProbePassage_eq_kron]
  exact AlgEntries.mul (AlgEntries.mul (AlgEntries.kronecker (AlgEntries.conjTranspose Ot.embAlgebraic)
    AlgEntries.one) (Os.cable_algebraic Ot.word)) (AlgEntries.kronecker AlgEntries.one Ot.embAlgebraic)

section Family

variable {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)

include L

/-- The cable of the code `s` through the word of `t` keeps the code idempotents: it intertwines the
embeddings on the two sides. -/
theorem CrossLaws.keep_e (s t : τ) :
    (Dt s).cable (Dt t).word * ((1 : Matrix (Dt s).code.H (Dt s).code.H ℂ) ⊗ₖ ((Dt t).emb * (Dt t).embᴴ)) =
      (((Dt t).emb * (Dt t).embᴴ) ⊗ₖ (1 : Matrix (Dt s).code.H (Dt s).code.H ℂ)) * (Dt s).cable (Dt t).word :=
  (matrixCarrierNaturality_iff_block _ _ _).mpr (L.natE s t)

omit L in
/-- The old carrier's passage through the word of `u` keeps the outer idempotent of the sort `o`. -/
theorem old_keep (u : τ) (o : Bool) :
    (oldCarrier S (Dt u).word).pass o * ((1 : Matrix (S.outer.X o) (S.outer.X o) ℂ) ⊗ₖ ((Dt u).emb * (Dt u).embᴴ)) =
      (((Dt u).emb * (Dt u).embᴴ) ⊗ₖ (1 : Matrix (S.outer.X o) (S.outer.X o) ℂ)) * (oldCarrier S (Dt u).word).pass o :=
  (matrixCarrierNaturality_iff_block _ _ _).mpr ((Dt u).oldE o)

/-- **Two new codes through a letter of charge `±1`** (Lemma 15.16: every crossing intertwines the passages through
`W` and `W^v`): the crossing of the first through the second is a half-braid for their half-passages. -/
theorem CrossLaws.braid_letter (s t : τ) (a : Fin (Charged.dLetters period)) (ha : Charged.IsKeptD period a) :
    ProbeHalfBraid (newCross (Dt s) (Dt t)) ((Dt s).letterPass a) ((Dt t).letterPass a) := by
  have h := (successive_hom_iff_braid ((Dt s).cable (Dt t).word) ((Dt s).letterPass a) ((Dt t).passA a ha)).mp
    (L.natPass s t a ha)
  have h2 := h.compress_second (Dt t).emb (Dt t).embIso
    (slide_of_keep _ _ (Dt t).embIso (L.keep_e Dt s t)) ((Dt t).slide_pass a ha)
  rwa [← (Dt t).letterPass_kept a ha] at h2

/-- **A new code, an outer code and a new code.** -/
theorem CrossLaws.braid_non (s : τ) (o : Bool) (u : τ) :
    ProbeHalfBraid (oldMix S (Dt s).code (Dt s).word (Dt s).emb o)ᴴ (newCross (Dt s) (Dt u))
      (oldMix S (Dt u).code (Dt u).word (Dt u).emb o) := by
  have h0 : ProbeHalfBraid (oldMix S (Dt s).code (Dt s).word (Dt s).emb o)ᴴ ((Dt s).cable (Dt u).word)
      ((oldCarrier S (Dt u).word).pass o) := by
    show ProbeHalfBraid _ (successiveCarrierPassage (successiveCarrierPassage _ _) _)
      (successiveCarrierPassage (successiveCarrierPassage (S.outer.cross o false) (S.outer.cross o true))
        ((oldWordCarrier S (Dt u).word).pass o))
    refine ProbeHalfBraid.successiveCarrier
      (ProbeHalfBraid.successiveCarrier ((Dt s).braid_noo o false) ((Dt s).braid_noo o true)) ?_
    rw [oldWordCarrier_pass]
    exact listCable_braid _ _ _ (Dt u).word fun a ha => by
      rw [(Dt s).letterPass_kept a ((Dt u).kept a ha)]
      exact ((Dt s).braid_letter a _ o).reversed ((Dt s).oldMix_unitary o).1 ((Dt s).oldMix_unitary o).2
  have h1 := h0.restrict (Dt u).emb (Dt u).embIso
    (restrictProbePassage_block_slide_of_projection _ _ (Dt u).embIso (L.keep_e Dt s u))
    (restrictProbePassage_block_slide_of_projection _ _ (Dt u).embIso (old_keep Dt u o))
  rwa [← oldMix_eq_restrict] at h1

/-- **Two new codes and an outer code.** -/
theorem CrossLaws.braid_nno (s t : τ) (o : Bool) :
    ProbeHalfBraid (newCross (Dt s) (Dt t)) (oldMix S (Dt s).code (Dt s).word (Dt s).emb o)ᴴ
      (oldMix S (Dt t).code (Dt t).word (Dt t).emb o)ᴴ :=
  (L.braid_non Dt s o t).rotate ((Dt t).oldMix_unitary o).1 ((Dt t).oldMix_unitary o).2

/-- **An outer code and two new codes.** -/
theorem CrossLaws.braid_onn (o : Bool) (t u : τ) :
    ProbeHalfBraid (oldMix S (Dt t).code (Dt t).word (Dt t).emb o) (oldMix S (Dt u).code (Dt u).word (Dt u).emb o)
      (newCross (Dt t) (Dt u)) := by
  have h0 : ProbeHalfBraid (oldMix S (Dt t).code (Dt t).word (Dt t).emb o) ((oldCarrier S (Dt u).word).pass o)
      ((Dt t).cable (Dt u).word) := by
    show ProbeHalfBraid _
      (successiveCarrierPassage (successiveCarrierPassage (S.outer.cross o false) (S.outer.cross o true))
        ((oldWordCarrier S (Dt u).word).pass o)) (successiveCarrierPassage (successiveCarrierPassage _ _) _)
    refine ProbeHalfBraid.successiveCarrier
      (ProbeHalfBraid.successiveCarrier ((Dt t).braid_ono o false) ((Dt t).braid_ono o true)) ?_
    rw [oldWordCarrier_pass]
    exact listCable_braid _ _ _ (Dt u).word fun a ha => by
      rw [(Dt t).letterPass_kept a ((Dt u).kept a ha)]
      exact (Dt t).braid_letter a _ o
  have h1 := h0.restrict (Dt u).emb (Dt u).embIso
    (restrictProbePassage_block_slide_of_projection _ _ (Dt u).embIso (old_keep Dt u o))
    (restrictProbePassage_block_slide_of_projection _ _ (Dt u).embIso (L.keep_e Dt t u))
  rwa [← oldMix_eq_restrict] at h1

/-- **Three new codes** (Section 15: the braid relations). -/
theorem CrossLaws.braid_nnn (s t u : τ) :
    ProbeHalfBraid (newCross (Dt s) (Dt t)) (newCross (Dt s) (Dt u)) (newCross (Dt t) (Dt u)) := by
  have h0 : ProbeHalfBraid (newCross (Dt s) (Dt t)) ((Dt s).cable (Dt u).word) ((Dt t).cable (Dt u).word) := by
    refine ProbeHalfBraid.successiveCarrier
      (ProbeHalfBraid.successiveCarrier (L.braid_nno Dt s t false) (L.braid_nno Dt s t true)) ?_
    exact listCable_braid _ _ _ (Dt u).word fun a ha => L.braid_letter Dt s t a ((Dt u).kept a ha)
  exact h0.restrict (Dt u).emb (Dt u).embIso
    (restrictProbePassage_block_slide_of_projection _ _ (Dt u).embIso (L.keep_e Dt s u))
    (restrictProbePassage_block_slide_of_projection _ _ (Dt u).embIso (L.keep_e Dt t u))

/-- The crossing of a new code through another keeps the range of the second. -/
theorem CrossLaws.carrier (s t : τ) :
    newCross (Dt s) (Dt t) * ((1 : Matrix (Dt s).code.H (Dt s).code.H ℂ) ⊗ₖ (Dt t).code.P) =
      ((Dt t).code.P ⊗ₖ (1 : Matrix (Dt s).code.H (Dt s).code.H ℂ)) * newCross (Dt s) (Dt t) := by
  refine (matrixCarrierNaturality_iff_block _ _ _).mpr fun b b' => ?_
  unfold newCross
  rw [restrictProbePassage_block]
  have iso := (Dt t).embIso
  have hP := L.natProgram s t b b'
  calc (Dt t).embᴴ * passageBlock ((Dt s).cable (Dt t).word) b b' * (Dt t).emb * (Dt t).code.P
      = (Dt t).embᴴ * (passageBlock ((Dt s).cable (Dt t).word) b b' *
          ((Dt t).emb * (Dt t).code.P * (Dt t).embᴴ)) * (Dt t).emb := by
        simp only [Matrix.mul_assoc, iso, Matrix.mul_one]
    _ = (Dt t).embᴴ * (((Dt t).emb * (Dt t).code.P * (Dt t).embᴴ) *
          passageBlock ((Dt s).cable (Dt t).word) b b') * (Dt t).emb := by rw [hP]
    _ = (Dt t).code.P * ((Dt t).embᴴ * passageBlock ((Dt s).cable (Dt t).word) b b' * (Dt t).emb) := by
        simp only [← Matrix.mul_assoc, iso, Matrix.one_mul]

/-- **The new codes with their crossings as a family of codes of Lemma 13.28** (Lemma 15.17). -/
def newFamily : FrobCodeFamily τ where
  code t := (Dt t).code
  T s t := newCross (Dt s) (Dt t)
  laws s t := ((Dt s).cable_laws (Dt t).word).restrictCarrier (Dt t).emb (Dt t).embIso (L.keep_e Dt s t)
  carrier s t := L.carrier Dt s t
  opposite := L.symm
  braid := L.braid_nnn Dt
  fixesCopy := L.comm

/-- **The passages of the outer codes through the new codes** (Section 15: the crossings with the old codes are the
old passage and its inverse): the restrictions of their passages through the opened words. -/
def newMixed : FrobMixedCrossing S.outer.toFrob (newFamily Dt L) where
  mix s t := oldMix S (Dt t).code (Dt t).word (Dt t).emb s
  laws s t := (Dt t).mix_laws s
  laws_adj s t := (Dt t).mix_laws_adj s
  carrier s t := (Dt t).mix_carrier s
  carrier_adj s t := by
    rw [show (S.outer.toFrob.code s).P = 1 from rfl, Matrix.one_kronecker_one, Matrix.one_kronecker_one,
      Matrix.mul_one, Matrix.one_mul]
  braid_oon s t u := (Dt u).braid_oon s t
  braid_ono s t u := (Dt t).braid_ono s u
  braid_noo s t u := (Dt s).braid_noo t u
  braid_onn s t u := L.braid_onn Dt s t u
  braid_non s t u := L.braid_non Dt s t u
  braid_nno s t u := L.braid_nno Dt s t u

/-- **The half-passages of the new codes through the right carrier of a kept grade** (Lemma 15.17). -/
def keptV (m : Charged.KeptGrade period) : (newFamily Dt L).Carrier (Fin q) where
  pass t := (Dt t).passV m
  laws t := (Dt t).passV_laws m
  braid s t := by
    have h := L.braid_letter Dt s t (Charged.keptDLetter period true m) (Charged.isKeptD_keptDLetter period true m)
    rw [(Dt s).letterPass_kept _ (Charged.isKeptD_keptDLetter period true m),
      (Dt t).letterPass_kept _ (Charged.isKeptD_keptDLetter period true m), Charged.keptSel_keptDLetter,
      Charged.keptSel_keptDLetter] at h
    simp only [↓reduceIte] at h
    exact h

/-- **The half-passages of the new codes through the left carrier of a kept grade** (Lemma 15.17). -/
def keptW (m : Charged.KeptGrade period) : (newFamily Dt L).Carrier (Fin q) where
  pass t := (Dt t).passW m
  laws t := (Dt t).passW_laws m
  braid s t := by
    have h := L.braid_letter Dt s t (Charged.keptDLetter period false m) (Charged.isKeptD_keptDLetter period false m)
    rw [(Dt s).letterPass_kept _ (Charged.isKeptD_keptDLetter period false m),
      (Dt t).letterPass_kept _ (Charged.isKeptD_keptDLetter period false m), Charged.keptSel_keptDLetter,
      Charged.keptSel_keptDLetter] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact h

/-- **The family of the new codes has algebraic entries** (for Lemma 15.17). -/
theorem newFamily_algebraic : (newFamily Dt L).Algebraic where
  P t := (Dt t).P_algebraic
  m t := (Dt t).m_algebraic
  η t := (Dt t).η_algebraic
  T s t := newCross_algebraic (Dt s) (Dt t)

/-- Every entry of the mixed passages of the new family is algebraic over `ℚ`. -/
theorem newMixed_algebraic : ∀ s t p p', IsAlgebraic ℚ ((newMixed Dt L).mix s t p p') :=
  fun s t => (Dt t).oldMix_algebraic s

end Family

end SymPlGH.Evaluation.Odd.Record
