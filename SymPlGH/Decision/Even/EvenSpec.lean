module

public import SymPlGH.Decision.Even.BranchSound
public import SymPlGH.Decision.Branch.PrimMatchProg
public import SymPlGH.Decision.Branch.CycCode

/-!
# The bounded specification of the sorted even branch

See Section 44. A certificate of the even branch is a pair: a shape of the word problem of Section 42
and a certificate `w` of Theorem 11.1. It is valid when `w` passes the full check of Theorem 11.1
(`primaryCertFull`, which describes the outcome) and the shape passes the even checks at the cyclic
datum computed from `w` (`cycOf c w`); its sentence is the sentence of the shape with the linear tests
of the branch (`evenSpec`).

* `evenSpec_soundBP`: soundness in the bounded form, given that every such pair at a sorted sheet with a
  true sentence supplies the inputs of `EvenSoundInputs`; the outcome of Theorem 11.1 matching `w`
  (`primaryCertFull_matches`) is available to the producer.
* `evenSpec_completeB`: completeness in the bounded form, given a pair of size at most the bound with a
  true sentence at every sheet of the branch with finite raw type.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Even

open SymPlGH.Decision.Bounded SymPlGH.Decision.Branch SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Assembly SymPlGH.Algorithm.Language

/-- The code type of the certificates of Theorem 11.1. -/
abbrev primCertT : Ty :=
  .prod (.prod .nat (.prod (.list .nat) (.prod (.list .nat) (.prod (.list .nat) (.list .nat)))))
    (.prod (.prod .nat (.prod .nat (.prod (.list (.prod .nat .nat)) (.list (.prod .nat .nat)))))
      (.prod .nat (.prod .nat (.prod .nat (.prod .nat (.prod (.list (.list .nat))
        (.prod (.list (.list (.option (.list (.option .nat))))) (.list (.list (.option .nat))))))))))

example : primCertT.denote = PrimCert := rfl
/-- The encoding of primary certificates given by `primCertT` is the standard one. -/
theorem primCertT_primcodable : primCertT.primcodable = (inferInstance : Primcodable PrimCert) := by
  simp only [primCertT, Ty.primcodable]

/-- **The bounded specification of the sorted even branch**, from the even checks of a shape at a
cyclic datum (`evenValid`), the linear tests (`tests`) and the size bound (`size`). -/
def evenSpec (evenValid : SheetCode → Option CycCode → Shape → Bool)
    (hval : Computable₂ fun (c : SheetCode) (x : (Ty.prod Prog.shapeT primCertT).denote) =>
      primaryCertFull c (x.2 : PrimCert) && evenValid c (cycOf c x.2) x.1)
    (tests : SheetCode → Shape → List TestSpec) (htests : Computable₂ tests)
    (size : SheetCode → ℕ) (hsize : Computable size) : BoundedSpec where
  cert := .prod Prog.shapeT primCertT
  fill x := (Shape.fillUniv x.1, x.2)
  fill_computable := Computable.pair (Shape.fillUniv_computable.comp Computable.fst) Computable.snd
  valid c x := primaryCertFull c (x.2 : PrimCert) && evenValid c (cycOf c x.2) x.1
  valid_computable := hval
  sent c x := Shape.compileV (x.1 : Shape) (tests c x.1)
  sent_computable := (Shape.compileV_code_computable.comp (Computable.pair
      (Computable.fst.comp Computable.snd)
      (htests.comp Computable.fst (Computable.fst.comp Computable.snd)))).of_eq fun _ => rfl
  size := size
  size_computable := hsize


variable {evenValid : SheetCode → Option CycCode → Shape → Bool}
  {hval : Computable₂ fun (c : SheetCode) (x : (Ty.prod Prog.shapeT primCertT).denote) =>
      primaryCertFull c (x.2 : PrimCert) && evenValid c (cycOf c x.2) x.1}
  {tests : SheetCode → Shape → List TestSpec} {htests : Computable₂ tests}
  {size : SheetCode → ℕ} {hsize : Computable size}

/-- **Soundness of the even branch in the bounded form**: every valid pair with a true sentence at a
sorted sheet carrying the data of Theorem 11.1 supplies the inputs. -/
theorem evenSpec_soundBP (spec : Compile.Bal.Branch → BoundedSpec)
    (he : spec Compile.Bal.Branch.sortedEven = evenSpec evenValid hval tests htests size hsize)
    (inputs : ∀ (c : SheetCode) (S : EdgeProblem) (s : Shape) (w : PrimCert) (L : List ℝ),
      branchOf c = Compile.Bal.Branch.sortedEven → Denotes c S → (sheet : S.IsSheet) → PrimaryDataOf S →
        Described c S L → primaryCertFull c w = true → evenValid c (cycOf c w) s = true →
          (s.compileV (tests c s)).Holds (envOf L) → Nonempty (EvenSoundInputs S sheet)) :
    BranchSoundBP spec Compile.Bal.Branch.sortedEven := by
  unfold BranchSoundBP
  rw [he]
  intro c S x L hb hd hS hP hL hv hh
  simp only [evenSpec, Bool.and_eq_true] at hv
  obtain ⟨I⟩ := inputs c S x.1 x.2 L hb hd hS hP hL hv.1 hv.2 hh
  exact I.frt

end SymPlGH.Decision.Even
