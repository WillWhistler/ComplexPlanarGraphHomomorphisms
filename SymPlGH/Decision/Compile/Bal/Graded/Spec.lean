module

public import SymPlGH.Decision.Compile.Bal.Graded.CheckTest
public import SymPlGH.Decision.Compile.Bal.Graded.Zeta
public import SymPlGH.Decision.Bounded.Fill
public import SymPlGH.Decision.Compile.Bal.Graded.SentenceT
public import SymPlGH.Decision.Compile.Bal.Graded.Requests

/-!
# The bounded specification of the sorted odd branch

See Section 44. A certificate of the sorted odd
branch is a triple `(s, g, w)`: the shape `s` of the corner problem in row form, its grading part `g`, and
the certificate `w` of Lemma 45.1. With `t` the two-power exponent of the cyclic datum `cycOf c w`:

* `gValid rv c (s, g, w)`: `w` passes the full check of Lemma 45.1 (`primaryCertFull`), it yields a cyclic
  datum, the shape and the grading part pass the checks `rv c w s g` of the branch (the palette of Theorem 44.2
  computed from the cyclic datum, the layout, the encoding and the decoding through the bridges), and the grading
  part passes `gpOK s g`, and the generators of the plain calculus are listed among those of the whole category
  (`Shape.plainGensListed`);
* `gSent tests c (s, g, w) = zetaWrap t (s.compileVT (tests c w s g) g)`: the sentence of the shape with the linear
  tests of the branch and the memberships of the requests of the grading part, with the chain of square roots
  pinning `ζ = exp(2πi/2^t)` quantified first;
* `gSpec`: the `BoundedSpec` with these, `fill` completing the universal lists of the shape and the requests of
  the grading part (Table 41.format), and a size bound.

`gSent_listed` unpacks a true sentence: a chain `Lz` at which `zetaN t = ζ`, and flat matrices passing the
listed checks, the further identities (which contain every identity required by the grading part), the
action and symmetry checks and the linear tests, read at the described numbers `Lz ++ L`.
`gSpec_soundBP` and `gSpec_completeB` give soundness and bounded completeness from the statements of the
branch in this unpacked form.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal.Graded

open SymPlGH.Decision.Bounded SymPlGH.Decision.Branch SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Assembly SymPlGH.Algorithm.Language

/-- The two-power exponent `t` of the cyclic datum of a certificate of Lemma 45.1 (`0` when there is none). -/
def tOf (c : SheetCode) (w : PrimCert) : ℕ := ((cycOf c w).map (·.1)).getD 0

/-- **The validity test of a certificate of the sorted odd branch.** -/
def gValid (rv : SheetCode → PrimCert → Shape → GPart → Bool) (c : SheetCode) (x : Shape × GPart × PrimCert) :
    Bool :=
  primaryCertFull c x.2.2 && (cycOf c x.2.2).isSome && rv c x.2.2 x.1 x.2.1 && gpOK x.1 x.2.1 &&
    x.1.plainGensListed

/-- **The sentence of a certificate of the sorted odd branch.** -/
def gSent (tests : SheetCode → PrimCert → Shape → GPart → List TestSpec) (c : SheetCode)
    (x : Shape × GPart × PrimCert) : RFormula :=
  zetaWrap (tOf c x.2.2) (x.1.compileVT (tests c x.2.2 x.1 x.2.1) x.2.1)

/-- The encoding of graded certificates given by `gCertT` is the standard one. -/
theorem gCertT_primcodable :
    gCertT.primcodable = (inferInstance : Primcodable (Shape × GPart × PrimCert)) := by
  simp only [gCertT, Ty.primcodable]

/-- The function `tOf` is computable. -/
theorem tOf_computable : Computable₂ tOf := by
  have h : Computable fun p : SheetCode × PrimCert => (cycOf p.1 p.2).map (·.1) :=
    (Primrec.option_map₁ (Primrec.fst : Primrec fun cc : CycCode => cc.1)).to_comp.comp cycOf_computable
  exact (Computable.option_getD h (Computable.const 0)).to₂

/-- `gValid` is computable in its arguments. -/
theorem gValid_computable' (rv : SheetCode → PrimCert → Shape → GPart → Bool)
    (hrv : Computable fun p : SheetCode × (Shape × GPart × PrimCert) => rv p.1 p.2.2.2 p.2.1 p.2.2.1) :
    Computable₂ (gValid rv) := by
  have hw : Computable fun p : SheetCode × (Shape × GPart × PrimCert) => p.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hs : Computable fun p : SheetCode × (Shape × GPart × PrimCert) => p.2.1 := Computable.fst.comp Computable.snd
  have hg : Computable fun p : SheetCode × (Shape × GPart × PrimCert) => p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have h1 : Computable fun p : SheetCode × (Shape × GPart × PrimCert) => primaryCertFull p.1 p.2.2.2 :=
    (primaryCertFull_computable.comp (Computable.pair Computable.fst hw) :)
  have h2 : Computable fun p : SheetCode × (Shape × GPart × PrimCert) => (cycOf p.1 p.2.2.2).isSome :=
    (Primrec.option_isSome.to_comp.comp (cycOf_computable.comp Computable.fst hw) :)
  have h4 : Computable fun p : SheetCode × (Shape × GPart × PrimCert) => gpOK p.2.1 p.2.2.1 :=
    (gpOK_computable.comp hs hg :)
  have h5 : Computable fun p : SheetCode × (Shape × GPart × PrimCert) => p.2.1.plainGensListed :=
    (Prog.plainGensListed_computable.comp hs :)
  exact (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp
    (Primrec.and.to_comp.comp h1 h2) hrv) h4) h5).to₂

/-- `gSent` is computable in its arguments. -/
theorem gSent_code_computable (tests : SheetCode → PrimCert → Shape → GPart → List TestSpec)
    (htests : Computable fun p : SheetCode × (Shape × GPart × PrimCert) => tests p.1 p.2.2.2 p.2.1 p.2.2.1) :
    Computable fun p : SheetCode × (Shape × GPart × PrimCert) => (gSent tests p.1 p.2).code := by
  have hw : Computable fun p : SheetCode × (Shape × GPart × PrimCert) => p.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hs : Computable fun p : SheetCode × (Shape × GPart × PrimCert) => p.2.1 := Computable.fst.comp Computable.snd
  have ht : Computable fun p : SheetCode × (Shape × GPart × PrimCert) => tOf p.1 p.2.2.2 :=
    (tOf_computable.comp Computable.fst hw :)
  have hg : Computable fun p : SheetCode × (Shape × GPart × PrimCert) => p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hc : Computable fun p : SheetCode × (Shape × GPart × PrimCert) =>
      (p.2.1.compileVT (tests p.1 p.2.2.2 p.2.1 p.2.2.1) p.2.2.1).code :=
    (Shape.compileVT_code_computable.comp (Computable.pair (Computable.pair hs htests) hg) :)
  exact zetaWrap_code_computable (t := fun p : SheetCode × (Shape × GPart × PrimCert) => tOf p.1 p.2.2.2)
    (φ := fun p => p.2.1.compileVT (tests p.1 p.2.2.2 p.2.1 p.2.2.1) p.2.2.1) ht hc

/-- **The bounded specification of the sorted odd branch**, from the checks `rv`, the linear tests `tests` of the
branch and a size bound. -/
def gSpec (rv : SheetCode → PrimCert → Shape → GPart → Bool)
    (hrv : Computable fun p : SheetCode × (Shape × GPart × PrimCert) => rv p.1 p.2.2.2 p.2.1 p.2.2.1)
    (tests : SheetCode → PrimCert → Shape → GPart → List TestSpec)
    (htests : Computable fun p : SheetCode × (Shape × GPart × PrimCert) => tests p.1 p.2.2.2 p.2.1 p.2.2.1)
    (size : SheetCode → ℕ) (hsize : Computable size) : BoundedSpec where
  cert := gCertT
  fill x := (Shape.fillUniv x.1, fillReq (Shape.fillUniv x.1) x.2.1, x.2.2)
  fill_computable := by
    change @Computable (Shape × GPart × PrimCert) (Shape × GPart × PrimCert) gCertT.primcodable
      gCertT.primcodable _
    rw [gCertT_primcodable]
    have hf : Computable fun x : Shape × GPart × PrimCert => Shape.fillUniv x.1 :=
      Shape.fillUniv_computable.comp Computable.fst
    exact Computable.pair hf (Computable.pair (fillReq_computable.comp hf (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd))
  valid := gValid rv
  valid_computable := by
    change @Computable₂ SheetCode (Shape × GPart × PrimCert) Bool _ gCertT.primcodable _ (gValid rv)
    rw [gCertT_primcodable]
    exact gValid_computable' rv hrv
  sent := gSent tests
  sent_computable := by
    change @Computable (SheetCode × (Shape × GPart × PrimCert)) (List Token)
      (@Primcodable.prod _ _ _ gCertT.primcodable) _ fun p => (gSent tests p.1 p.2).code
    rw [gCertT_primcodable]
    exact gSent_code_computable tests htests
  size := size
  size_computable := hsize

variable {rv : SheetCode → PrimCert → Shape → GPart → Bool}
  {hrv : Computable fun p : SheetCode × (Shape × GPart × PrimCert) => rv p.1 p.2.2.2 p.2.1 p.2.2.1}
  {tests : SheetCode → PrimCert → Shape → GPart → List TestSpec}
  {htests : Computable fun p : SheetCode × (Shape × GPart × PrimCert) => tests p.1 p.2.2.2 p.2.1 p.2.2.1}
  {size : SheetCode → ℕ} {hsize : Computable size}

/-- **Soundness of the sorted odd branch in the bounded form**, from the statement that a valid certificate
whose shape's sentence holds at a chain pinning `ζ` gives finite raw type at a sorted sheet carrying the data
of Lemma 45.1. -/
theorem gSpec_soundBP (spec : Compile.Bal.Branch → BoundedSpec)
    (he : spec Compile.Bal.Branch.sortedOdd = gSpec rv hrv tests htests size hsize)
    (inputs : ∀ (c : SheetCode) (S : EdgeProblem) (s : Shape) (g : GPart) (w : PrimCert) (L : List ℝ),
      branchOf c = Compile.Bal.Branch.sortedOdd → Denotes c S → S.IsSheet → PrimaryDataOf S →
        Described c S L → primaryCertFull c w = true → (cycOf c w).isSome = true → rv c w s g = true →
          gpOK s g = true → s.plainGensListed = true → ∀ Lz : List ℝ, Lz.length = zetaVars (tOf c w) →
            NumC.val (envOf (Lz ++ L)) (zetaN (tOf c w)) = zetaTwo (tOf c w) →
              (s.compileVT (tests c w s g) g).Holds (envOf (Lz ++ L)) → S.FRT) :
    BranchSoundBP spec Compile.Bal.Branch.sortedOdd := by
  unfold BranchSoundBP
  rw [he]
  intro c S x L hb hd hS hP hL hv hh
  simp only [gSpec, gValid, Bool.and_eq_true] at hv
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hv
  obtain ⟨Lz, hl, hz, hφ⟩ := zetaWrap_sound (show (gSent tests c x).Holds (envOf L) from hh)
  exact inputs c S x.1 x.2.1 x.2.2 L hb hd hS hP hL h1 h2 h3 h4 h5 Lz hl hz hφ

/-- **Completeness of the sorted odd branch in the bounded form**: at every sheet of the branch with finite
raw type a certificate (shape without universal lists, grading part without requests, certificate of Lemma 45.1)
of size at most the bound whose completion is valid and whose sentence holds at every chain pinning `ζ`. -/
theorem gSpec_completeB (spec : Compile.Bal.Branch → BoundedSpec)
    (he : spec Compile.Bal.Branch.sortedOdd = gSpec rv hrv tests htests size hsize)
    (exists_cert : ∀ (c : SheetCode) (S : EdgeProblem) (L : List ℝ),
      branchOf c = Compile.Bal.Branch.sortedOdd → Denotes c S → S.IsSheet → S.FRT → Described c S L →
        ∃ (s : Shape) (g : GPart) (w : PrimCert),
          tyNorm gCertT ((s, g, w) : Shape × GPart × PrimCert) ≤ size c ∧
          primaryCertFull c w = true ∧ (cycOf c w).isSome = true ∧
          rv c w s.fillUniv (fillReq s.fillUniv g) = true ∧ gpOK s.fillUniv (fillReq s.fillUniv g) = true ∧
          s.fillUniv.plainGensListed = true ∧
          ∀ Lz : List ℝ, Lz.length = zetaVars (tOf c w) →
            NumC.val (envOf (Lz ++ L)) (zetaN (tOf c w)) = zetaTwo (tOf c w) →
              (s.fillUniv.compileVT (tests c w s.fillUniv (fillReq s.fillUniv g)) (fillReq s.fillUniv g)).Holds
                (envOf (Lz ++ L))) :
    BranchCompleteB spec Compile.Bal.Branch.sortedOdd := by
  unfold BranchCompleteB
  rw [he]
  intro c S L hb hd hS hf hL
  obtain ⟨s, g, w, hn, h1, h2, h3, h4, h5, hh⟩ := exists_cert c S L hb hd hS hf hL
  refine ⟨((s, g, w) : Shape × GPart × PrimCert), hn, ?_, zetaWrap_complete _ _ L hh⟩
  simp only [gSpec, gValid, h1, h2, h3, h4, h5, Bool.and_self]

end SymPlGH.Decision.Compile.Bal.Graded
