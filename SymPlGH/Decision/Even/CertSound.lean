module

public import SymPlGH.Decision.Even.CertTestLink
public import SymPlGH.Decision.Even.BranchSound

/-!
# The inputs of the even branch from a passing certificate

See Theorems 41.3, 42.1 and 42.2. An even certificate whose actions of the
reference are literal identities (`ActOK`) has the reference `ℂ` in its slot model (`scalarRef_of_lits`).
A true sentence of its augmented shape then supplies, in the slot model, the names, the frame, the rules,
the lists closed under the rules and the head and tail tests of `EvenSoundInputs` (`evenSoundInputs_of_cert`). The
remaining fields are the cyclic datum of Theorem 11.1 at the size `q` of the layout, the containment of
Theorem 42.1 for the data of the slot model (the open reduction), and the decision direction of Theorem 11.1;
they enter as hypotheses.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Even.Cert

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal Matrix
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Even SymPlGH.Decision.Replica
open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.TwoSorted SymPlGH.Decision.Arithmetic

/-- The literal entries of the identity of size `n`. -/
def idLit (n : ℕ) : List (List NumC) :=
  (List.range n).map fun i => (List.range n).map fun j => if i = j then (CP.int 1, CP.int 1) else (CP.int 0, CP.int 1)

/-- **The actions of the reference are literal identities**: for every letter code the left and right
action slots of the basis element `0` hold the literal identity of its size. -/
structure ActOK (s : Shape) : Prop where
  left : ∀ c < s.dims.length + 1, s.actLIdx c 0 < s.mats.length ∧
    s.mats.getD (s.actLIdx c 0) (0, 0, none) = (s.cdim c, s.cdim c, some (idLit (s.cdim c)))
  right : ∀ c < s.dims.length + 1, s.actRIdx c 0 < s.mats.length ∧
    s.mats.getD (s.actRIdx c 0) (0, 0, none) = (s.cdim c, s.cdim c, some (idLit (s.cdim c)))

/-- A slot holding the identity literal stores the identity matrix. -/
theorem mat_idLit {s : Shape} {lay : EvenLayout} {k n : ℕ} {A : ℕ → FM} {L : List ℝ}
    (hl : (evenAug s lay).Lits L A) (hk : k < s.mats.length)
    (he : s.mats.getD k (0, 0, none) = (n, n, some (idLit n))) : (evenAug s lay).mat A k = fid n := by
  have hk' : (evenAug s lay).mats.getD k (0, 0, none) = (n, n, some (idLit n)) := by
    rw [evenAug_getD_old s lay hk, he]
  have hr : (evenAug s lay).rows k = n := by rw [Shape.rows, hk']
  have hc : (evenAug s lay).cols k = n := by rw [Shape.cols, hk']
  have hlit : (evenAug s lay).litOf k = some (idLit n) := by rw [Shape.litOf, hk']
  funext i j
  simp only [Shape.mat, fbox, hr, hc, fid]
  by_cases hij : i < n ∧ j < n
  · simp only [hij.1, hij.2, and_self, ↓reduceIte]
    rw [(hl k _ hlit i (hr ▸ hij.1) j (hc ▸ hij.2)).2]
    simp only [Shape.lnum, idLit, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hij.1,
      List.getElem?_range hij.2, Option.map_some, Option.getD_some]
    by_cases hia : i = j
    · subst hia; simp [NumC.val, CP.eval_int, hij.1]
    · simp [hia, NumC.val, CP.eval_int]
  · simp only [hij, ↓reduceIte]
    split_ifs with h'
    · exact absurd ⟨h'.2, h'.1 ▸ h'.2⟩ hij
    · rfl

/-- Boxing to size zero gives the identity of size zero. -/
theorem fbox_zero_dim (F : FM) : fbox 0 0 F = fid 0 := by
  funext i j; simp [fbox, fid]

/-- **Literal identity actions give the reference `ℂ`.** -/
theorem scalarRef_of_lits {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {L : List ℝ} (hk : s.kdim = 1)
    (ha : ActOK s) (hl : (evenAug s lay).Lits L A) : ScalarRef (evenAug s lay) A where
  kdim := hk
  actL c := by
    by_cases hc : c < s.dims.length + 1
    · obtain ⟨h1, h2⟩ := ha.left c hc
      rw [evenAug_actLIdx, evenAug_cdim, mat_idLit hl h1 h2, fbox_of_boxed (boxed_fid _)]
    · have h0 : (evenAug s lay).cdim c = 0 := by
        have hc0 : c ≠ 0 := by omega
        simp only [evenAug_cdim, Shape.cdim, Shape.dim, hc0, ↓reduceIte]
        exact List.getD_eq_default _ _ (by rw [evenAug_dims]; omega)
      rw [h0, fbox_zero_dim]
  actR c := by
    by_cases hc : c < s.dims.length + 1
    · obtain ⟨h1, h2⟩ := ha.right c hc
      rw [evenAug_actRIdx, evenAug_cdim, mat_idLit hl h1 h2, fbox_of_boxed (boxed_fid _)]
    · have h0 : (evenAug s lay).cdim c = 0 := by
        have hc0 : c ≠ 0 := by omega
        simp only [evenAug_cdim, Shape.cdim, Shape.dim, hc0, ↓reduceIte]
        exact List.getD_eq_default _ _ (by rw [evenAug_dims]; omega)
      rw [h0, fbox_zero_dim]

/-- **The containment of Theorem 42.1 for the data of the slot model** of a passing certificate (data read
from the shape with the listed constants and the further identities, passing the listed checks of the word
problem, with the reference `ℂ`): for some embedding of the field of the cyclic datum into `ℂ`, the reading of
every neutral table of the datum is a nonzero multiple of a table `g` with values in `ℚ(ζ_h)`, `h` the tag period,
and a nonzero multiple of the mixed replica of `g` at the digit exponents `(1,1,1,3)` is a finite sum of end
readings of the names, the joint frame on the replica mark colours and the joint rules of the certificate. -/
def EvenContain (s : Shape) (lay : EvenLayout) (hok : LayOK s lay) (hq : lay.q ^ 4 = lay.kd lay.mk)
    {entryPeriod : ℕ} {Pr : Presentation lay.q lay.q} {Rp : ResiduePalette Pr} {Dp : FramedProductData Pr Rp}
    (Cy : FramedCyclicPresentation Dp entryPeriod) : Prop :=
  ∀ (A : ℕ → FM) {L : List ℝ} (_hlits : (evenAug s lay).Lits L A) (_hex : (evenAug s lay).Extra A)
    (ha : (evenAug s lay).ActionChecks A) (_hD : (Shape.slotModel ha).slotDt.Matches)
    (_hl : (Shape.slotModel ha).ListedChecksAt (Shape.slotModel ha).slotDt) (_hs : ScalarRef (evenAug s lay) A)
    (h : EvenFlat (Shape.slotModel ha).r (Shape.slotModel ha).R (Shape.slotModel ha).D)
    (hP : (Shape.slotModel ha).slotDt.P.Unitary (Shape.slotModel ha).d)
    (hE : (Shape.slotModel ha).slotDt.E.Isometric (Shape.slotModel ha).d),
    ∃ e : Cy.field.K →+* ℂ, ∀ f ∈ Cy.leftNeutralTables,
      ∃ (g : Fin lay.q × Fin lay.q → cycField Cy.tagPeriod) (κ : ℂ), κ ≠ 0 ∧ (∀ z, e (f z) = κ * (g z : ℂ)) ∧
        ∃ c : ℂ, c ≠ 0 ∧ ∃ terms : List (Matrix (Fin 4 → Fin lay.q) (Fin 4 → Fin lay.q) ℂ),
          (∀ t ∈ terms, EndReading (namesOf (Shape.slotModel ha) _ h hP hE)
            ((jointFrame (mkOf (Shape.slotModel ha) _ h hP hE hok)).comapMarks
              (markEquiv (Shape.slotModel ha) _ h hP hE lay (mkOf (Shape.slotModel ha) _ h hP hE hok) hq))
            (jointRules (mkOf (Shape.slotModel ha) _ h hP hE hok) (tensorOf (Shape.slotModel ha) _ h hP hE lay)
              (namesOf (Shape.slotModel ha) _ h hP hE)) t) ∧
          zipL 4 terms.sum = c • mixedReplica Cy.tagPeriod sortedLam g

/-- **The inputs of the soundness of the even branch from a passing certificate** (for Theorem 42.1):
a true sentence of the augmented shape of an even certificate with valid structure gives the names, the
frame, the rules, the lists with `hL` and the head and tail tests in its slot model; with the cyclic datum of
Theorem 11.1 at the size of the layout (its tag period not divisible by `3`), the containment of Theorem 42.1 for these
data and the decision direction of Theorem 11.1, the inputs of `EvenSoundInputs` exist. -/
theorem evenSoundInputs_of_cert {Sh : SymPlGH.Assembly.EdgeProblem} (sheet : Sh.IsSheet) {s : Shape}
    {lay : EvenLayout} {L : List ℝ} (hok : LayOK s lay) (hact : ActOK s)
    (hq : lay.q ^ 4 = lay.kd lay.mk)
    (hh : ((evenAug s lay).compileV []).Holds (envOf L))
    {entryPeriod : ℕ} {Pr : Presentation lay.q lay.q} {Rp : ResiduePalette Pr} {Dp : FramedProductData Pr Rp}
    (Cy : FramedCyclicPresentation Dp entryPeriod) (h3 : Nat.Coprime 3 Cy.tagPeriod)
    (contain : EvenContain s lay hok hq Cy)
    (bridge : (∀ f ∈ Cy.leftNeutralTables, SymPlGH.HasTorsionRatios f) → Sh.ExactFlat (Sh.sheetPeriod sheet)) :
    Nonempty (EvenSoundInputs Sh sheet) := by
  obtain ⟨A, -, hl, hEx, ha, -, hD, hlist, -⟩ := Shape.listed_slot_of_compileV _ [] L hh
  have hsr := scalarRef_of_lits hok.kdim hact hl
  have h := Shape.slotModel_evenFlat ha hsr hok.nsym
  have ht := Shape.slotModel_trivFlat ha hsr hok.nsym
  have hP := hlist.unitary
  have hE := hlist.isometric
  have hS := hlist.slots
  obtain ⟨e, he⟩ := contain A hl hEx ha hD hlist hsr h hP hE
  exact ⟨{
    q := lay.q
    entryPeriod := entryPeriod
    P := Pr
    R := Rp
    D := Dp
    C := Cy
    e := e
    N := Cy.tagPeriod
    p := 3
    lam := sortedLam
    hlam := detectsTorsion_sortedLam Cy.tag_period_positive Cy.even h3
    ι := Option (evenAug s lay).Rem, Hc := NameCol (Shape.slotModel ha).r (Shape.slotModel ha).R
      (Shape.slotModel ha).D,
    finHc := fun _ => inferInstance, decHc := fun _ => inferInstance,
    Nm := namesOf (Shape.slotModel ha) _ h hP hE,
    F := (jointFrame (mkOf (Shape.slotModel ha) _ h hP hE hok)).comapMarks
      (markEquiv (Shape.slotModel ha) _ h hP hE lay (mkOf (Shape.slotModel ha) _ h hP hE hok) hq),
    Rl := jointRules (mkOf (Shape.slotModel ha) _ h hP hE hok) (tensorOf (Shape.slotModel ha) _ h hP hE lay)
      (namesOf (Shape.slotModel ha) _ h hP hE),
    L := listsOf (numOf (Shape.slotModel ha) _ h hP hE lay) (mkOf (Shape.slotModel ha) _ h hP hE hok)
      (flatL (Shape.slotModel ha) _ h hP hE),
    hL := hL_of_flatClosure (flatClosureOf (Shape.slotModel ha) _ h hP hE hok hD hS ht hEx),
    tests := tests_of_flatTests (rep_dec (Shape.slotModel ha) _ h hP hE lay)
      (flatTests_of_extra (Shape.slotModel ha) _ h hP hE hok hD hS ht hEx hl hq),
    contain := he,
    bridge := bridge }⟩

end SymPlGH.Decision.Even.Cert
