module

public import SymPlGH.Decision.Even.CertSound
public import SymPlGH.Decision.Even.EvenSpec

/-!
# The bounded specification of the sorted even branch with the augmented sentence

See Section 42. A certificate is a pair (shape, certificate of Theorem 11.1);
it is valid when the latter certificate passes the full check and the shape passes the even checks at
the cyclic datum; its sentence is the sentence of the shape augmented by the interval calculation of its
layout (`evenAug`), with no further linear tests (`evenSpecA`). Soundness follows from the inputs of
`EvenSoundInputs` (`evenSpecA_soundBP`), and these come from a passing certificate whose even checks give
the structure of `LayOK` and `ActOK`, together with the cyclic datum, the containment and the decision
direction of Theorem 11.1 (`evenSpecA_inputs`). Completeness is the existence of a bounded valid pair with a
true sentence (`evenSpecA_completeB`). The shape is taken as listed (`fill` is the identity): Theorem 42.2 needs no
symmetric generators, so no universal list of Lemma 43.1, and the certificate lists, for each tested pair
of words, its coherence diagram itself.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Even.Cert

open SymPlGH.Decision.Bounded SymPlGH.Decision.Branch SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even
open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Assembly SymPlGH.Algorithm.Language
open SymPlGH.Decision.Compile SymPlGH.TwoSorted

/-- The layout read from the header of a shape. -/
def layOf (s : Shape) : EvenLayout := (s.layout EvenLayout).getD default

/-- **The bounded specification of the sorted even branch** with the augmented sentence. -/
def evenSpecA (evenValid : SheetCode → Option CycCode → Shape → Bool)
    (hval : Computable₂ fun (c : SheetCode) (x : (Ty.prod Prog.shapeT primCertT).denote) =>
      primaryCertFull c (x.2 : PrimCert) && evenValid c (cycOf c x.2) x.1)
    (haug : Computable fun s : Shape => evenAug s (layOf s))
    (size : SheetCode → ℕ) (hsize : Computable size) : BoundedSpec where
  cert := .prod Prog.shapeT primCertT
  fill x := x
  fill_computable := Computable.id
  valid c x := primaryCertFull c (x.2 : PrimCert) && evenValid c (cycOf c x.2) x.1
  valid_computable := hval
  sent _ x := Shape.compileV (evenAug (x.1 : Shape) (layOf x.1)) []
  sent_computable := (Shape.compileV_code_computable.comp (Computable.pair
      (haug.comp (Computable.fst.comp Computable.snd)) (Computable.const []))).of_eq fun _ => rfl
  size := size
  size_computable := hsize

variable {evenValid : SheetCode → Option CycCode → Shape → Bool}
  {hval : Computable₂ fun (c : SheetCode) (x : (Ty.prod Prog.shapeT primCertT).denote) =>
      primaryCertFull c (x.2 : PrimCert) && evenValid c (cycOf c x.2) x.1}
  {haug : Computable fun s : Shape => evenAug s (layOf s)} {size : SheetCode → ℕ} {hsize : Computable size}

/-- **Soundness of the even branch in the bounded form**, from the inputs at every valid pair with a true
sentence. -/
theorem evenSpecA_soundBP (spec : Compile.Bal.Branch → BoundedSpec)
    (he : spec Compile.Bal.Branch.sortedEven = evenSpecA evenValid hval haug size hsize)
    (inputs : ∀ (c : SheetCode) (S : EdgeProblem) (s : Shape) (w : PrimCert) (L : List ℝ),
      branchOf c = Compile.Bal.Branch.sortedEven → Denotes c S → (sheet : S.IsSheet) → PrimaryDataOf S →
        Described c S L → primaryCertFull c w = true → evenValid c (cycOf c w) s = true →
          ((evenAug s (layOf s)).compileV []).Holds (envOf L) → Nonempty (EvenSoundInputs S sheet)) :
    BranchSoundBP spec Compile.Bal.Branch.sortedEven := by
  unfold BranchSoundBP
  rw [he]
  intro c S x L hb hd hS hP hL hv hh
  simp only [evenSpecA, Bool.and_eq_true] at hv
  obtain ⟨I⟩ := inputs c S x.1 x.2 L hb hd hS hP hL hv.1 hv.2 hh
  exact I.frt

/-- **The inputs of the even branch at a valid pair** (for Theorem 42.1): if the even checks give
the structure of the certificate, and at every valid pair at a sorted sheet there are the cyclic datum of
Theorem 11.1 at the size of the layout, the containment of Theorem 42.1 for the data of the slot model and the
decision direction of Theorem 11.1, then every valid pair with a true sentence supplies `EvenSoundInputs`. -/
theorem evenSpecA_inputs
    (hstruct : ∀ c cc s, evenValid c cc s = true → LayOK s (layOf s) ∧ ActOK s ∧
      (layOf s).q ^ 4 = (layOf s).kd (layOf s).mk ∧ 0 < (layOf s).N)
    (producers : ∀ (c : SheetCode) (S : EdgeProblem) (s : Shape) (w : PrimCert),
      branchOf c = Compile.Bal.Branch.sortedEven → Denotes c S → (sheet : S.IsSheet) → PrimaryDataOf S →
        primaryCertFull c w = true → evenValid c (cycOf c w) s = true → (hok : LayOK s (layOf s)) →
        (hq : (layOf s).q ^ 4 = (layOf s).kd (layOf s).mk) →
        ∃ (entryPeriod : ℕ) (Pr : Presentation (layOf s).q (layOf s).q) (Rp : ResiduePalette Pr)
          (Dp : FramedProductData Pr Rp) (Cy : FramedCyclicPresentation Dp entryPeriod),
          Nat.Coprime 3 Cy.tagPeriod ∧ EvenContain s (layOf s) hok hq Cy ∧
          ((∀ f ∈ Cy.leftNeutralTables, SymPlGH.HasTorsionRatios f) → S.ExactFlat (S.sheetPeriod sheet))) :
    ∀ (c : SheetCode) (S : EdgeProblem) (s : Shape) (w : PrimCert) (L : List ℝ),
      branchOf c = Compile.Bal.Branch.sortedEven → Denotes c S → (sheet : S.IsSheet) → PrimaryDataOf S →
        Described c S L → primaryCertFull c w = true → evenValid c (cycOf c w) s = true →
          ((evenAug s (layOf s)).compileV []).Holds (envOf L) → Nonempty (EvenSoundInputs S sheet) := by
  intro c S s w L hb hd sheet hP _ hw hv hh
  obtain ⟨hok, hact, hq, -⟩ := hstruct c _ s hv
  obtain ⟨_, _, _, _, Cy, h3, hcont, hbr⟩ := producers c S s w hb hd sheet hP hw hv hok hq
  exact evenSoundInputs_of_cert sheet hok hact hq hh Cy h3 hcont hbr

end SymPlGH.Decision.Even.Cert
