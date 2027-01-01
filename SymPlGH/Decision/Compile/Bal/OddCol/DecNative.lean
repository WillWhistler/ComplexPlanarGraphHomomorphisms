module

public import SymPlGH.Decision.Compile.Bal.OddCol.ColTable
public import SymPlGH.Decision.Compile.Bal.OddCol.DecReplica

/-!
# The decoded columns lie in the native span

Theorems 44.2 and 44.4 with Section 43: at the column table of the inputs of the odd column
supply, the decoding `|η|⁻² (J Π)^†` of the column table (`decOf`) applied to the flat column of `ψ⁻¹ G(f) ψ col(e)`
is `|η|⁻²` times the decoded value `Π^† J₀^† G(f) col(e)` of the inputs (`decOf_flat_eq`): the flat columns are
isometric, the columns of the flat encoding `J` are the flat columns of the encoded literal basis vectors and those of
`J₀` their coordinate columns (`fadj_encL_flat`). So, along every natural map to the tested word, it lies in the span
of the mixed replica reads (`decOf_flat_mem_span`, from `odd_decoded_replica`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Diagram SymPlGH.Decision.Spaces
open SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Compile.Bal.OddPal SymPlGH.Decision.Branch
open SymPlGH.Decision.Run SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Decision.Loops.Cut
open SymPlGH.Decision.Replica SymPlGH.Decision.ReplicaDatum
open SymPlGH.Decision.Compile.Bal.OrdPal (posRep)

universe u v

/-! ### Encoded literal vectors and coordinate columns -/

section Enc

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  (G : BimFunctor d F) (D : ChainData d act) {q : ℕ} (enc : ∀ b, Fin q → (G.obj (D.letter b)).bim.ι → ℂ)

/-- **An encoded literal vector reads only the first column of the literal column.** -/
theorem encVec_congr : ∀ (T : List Bool) {σ σ' : FM}, (∀ r, σ r 0 = σ' r 0) →
    encVec G D enc T σ = encVec G D enc T σ'
  | [], σ, σ', h => by
    show σ 0 0 • (mat G.ε.hom *ᵥ unitVec F) = σ' 0 0 • (mat G.ε.hom *ᵥ unitVec F)
    rw [h 0]
  | b :: T, σ, σ', h => by
    show mat (G.μ (D.letter b) (D.wordObj T)).hom *ᵥ ∑ i : Fin q,
        balancedVec (enc b i) (encVec G D enc T fun r c => σ (i * q ^ T.length + r) c) =
      mat (G.μ (D.letter b) (D.wordObj T)).hom *ᵥ ∑ i : Fin q,
        balancedVec (enc b i) (encVec G D enc T fun r c => σ' (i * q ^ T.length + r) c)
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [encVec_congr T (σ := fun r c => σ (i * q ^ T.length + r) c) (σ' := fun r c => σ' (i * q ^ T.length + r) c)
      fun r => h _]

end Enc

/-- The flat vector of a vector is its column in the standard enumeration. -/
theorem vecFlat_eq_colE {α : Type} [Fintype α] (v : α → ℂ) : vecFlat v = colE (Fintype.equivFin α) v := rfl

/-! ### The adjoint of the flat encoding on flat columns -/

section Gram

variable {Db : BalData} {Cw : Type u} [Category.{v} Cw] [MonoidalCategory Cw] [Preadditive Cw] [Linear ℂ Cw]
  [MonoidalPreadditive Cw] [MonoidalLinear ℂ Cw] {dw : MonoidalDagger Cw} {act : ActualClass dw}
  {D : ChainData dw act} {Gw : BimFunctor dw Db.F} (L : CarrierLetters Db D Gw) {q : ℕ}
  (enc : ∀ b, Fin q → (Gw.obj (D.letter b)).bim.ι → ℂ)

namespace CarrierLetters

/-- **The adjoint of the flat encoding on a flat column is the adjoint of the coordinate encoding on its coordinate
column** (Section 43): both have the entries `⟨j(e_x), w⟩` (the flat columns are isometric). -/
theorem fadj_encL_flat (T : List Bool) (w : (Gw.obj (D.wordObj T)).bim.ι → ℂ) :
    fmul (q ^ T.length) (szL Db.flatCat.dim (olc (L.codes T))) 1
        (fadj (szL Db.flatCat.dim (olc (L.codes T))) (q ^ T.length)
          (encL Db.flatCat L.cL (L.encF enc) q (etaV Db.F) T)) (L.flat T w) =
      fmul (q ^ T.length) (Fintype.card (Gw.obj (D.wordObj T)).bim.ι) 1
        (fadj (Fintype.card (Gw.obj (D.wordObj T)).bim.ι) (q ^ T.length) (wordEnc Gw D enc T)) (vecFlat w) := by
  have hcol : ∀ x < q ^ T.length, ∀ a < szL Db.flatCat.dim (olc (L.codes T)),
      encL Db.flatCat L.cL (L.encF enc) q (etaV Db.F) T a x = L.flat T (encVec Gw D enc T (ecol x)) a 0 := by
    intro x hx a ha
    rw [L.flat_encVec enc T (ecol x), fmul_ecol_apply hx ha]
  have hcong : ∀ x : ℕ, encVec Gw D enc T (ecol x) = encVec Gw D enc T (fun r _ => if r = x then 1 else 0) :=
    fun x => encVec_congr Gw D enc T fun r => by simp [ecol]
  refine Boxed.ext (boxed_fmul _ _ _ _ _) (boxed_fmul _ _ _ _ _) fun x hx y hy => ?_
  obtain rfl : y = 0 := Nat.lt_one_iff.1 hy
  simp only [fmul, fadj, ite_eq_left (And.intro hx hy)]
  have e1 : ∀ a ∈ Finset.range (szL Db.flatCat.dim (olc (L.codes T))),
      (if x < q ^ T.length ∧ a < szL Db.flatCat.dim (olc (L.codes T)) then
        star (encL Db.flatCat L.cL (L.encF enc) q (etaV Db.F) T a x) else 0) * L.flat T w a 0 =
      star (L.flat T (encVec Gw D enc T (ecol x)) a 0) * L.flat T w a 0 := by
    intro a ha
    have ha' := Finset.mem_range.1 ha
    rw [ite_eq_left ⟨hx, ha'⟩, hcol x hx a ha']
  have e2 : ∀ a ∈ Finset.range (Fintype.card (Gw.obj (D.wordObj T)).bim.ι),
      (if x < q ^ T.length ∧ a < Fintype.card (Gw.obj (D.wordObj T)).bim.ι then
        star (wordEnc Gw D enc T a x) else 0) * vecFlat w a 0 =
      star (vecFlat (encVec Gw D enc T (ecol x)) a 0) * vecFlat w a 0 := by
    intro a ha
    have ha' := Finset.mem_range.1 ha
    rw [ite_eq_left ⟨hx, ha'⟩]
    show star (if x < q ^ T.length then vecFlat (encVec Gw D enc T fun r _ => if r = x then 1 else 0) a 0 else 0) *
      vecFlat w a 0 = _
    rw [ite_eq_left hx, hcong x]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, L.flat_dot, vecFlat_eq_colE, vecFlat_eq_colE, colE_dot]

end CarrierLetters

end Gram

/-! ### The decoding of the column table and the decoded values of the inputs -/

section Decoded

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {x : OddInts} {c : SheetCode} {w : PrimCert} {Od : OddDetectorData d} {G : BimFunctor d F}
  {I : OddColumnInputs x c w Od G}
  {A : ℕ → BimCat F} {dims : List ℕ} {hc : ∀ g, Fintype.card (A g).bim.ι = dims.getD g 0}
  (L : CarrierLetters (balDataOf A dims hc) I.D I.Gw)

namespace CarrierLetters

/-- **The decoding of the column table on the flat column of an image is the decoded value of the inputs**, up to
`|η|⁻²` (Theorem 44.2). -/
theorem decOf_flat_eq {T : List Bool}
    (f : I.E.obj (I.D.wordObj T) ⟶ I.E.obj (I.D.wordObj (testedW I.cc))) (v : (I.Gw.obj (I.D.wordObj T)).bim.ι → ℂ) :
    fmul (litQ I.cc * litQ I.cc)
        (szL (balDataOf A dims hc).flatCat.dim (List.replicate (2 * 2 ^ (I.cc.1 + 1)) (L.cL false))) 1 L.decOf
        (L.flat (testedW I.cc) (mat ((I.ψ _).inv ≫ G.map f ≫ (I.ψ _).hom) *ᵥ v)) =
      (etaN F)⁻¹ • decodedAt I f v := by
  have key := L.fadj_encL_flat I.enc (testedW I.cc) (mat ((I.ψ _).inv ≫ G.map f ≫ (I.ψ _).hom) *ᵥ v)
  rw [L.codes_testedW] at key
  simp only [testedW, List.length_replicate] at key
  unfold decOf decodedAt
  simp only [testedW, List.length_replicate]
  rw [fmul_smul_left, fadj_fmul, fmul_assoc, key]

/-- **The decoded columns lie in the native span** (Section 44 and Theorem 41.3): along every natural map from the
image of the word of an expression of the table to the image of the tested word, the decoding of the column table on
the flat column of the image of the column of the expression lies in the span of the mixed replica reads at the digit
exponents of the native two-port tables of the original cyclic datum. -/
theorem decOf_flat_mem_span {g : I.Tl.Gl} (e : LineExpr I.tab g)
    (f : I.E.obj (I.D.wordObj e.wd) ⟶ I.E.obj (I.D.wordObj (testedW I.cc))) (hf : ∀ y, (Od.Xs y).Natural f) :
    fmul (litQ I.cc * litQ I.cc)
        (szL (balDataOf A dims hc).flatCat.dim (List.replicate (2 * 2 ^ (I.cc.1 + 1)) (L.cL false))) 1 L.decOf
        (L.flat (testedW I.cc) (mat ((I.ψ _).inv ≫ G.map f ≫ (I.ψ _).hom) *ᵥ I.col e)) ∈
      Submodule.span ℂ (mixedReads I.N I.lam (posRep (3 + 1) I.q₀) (twoPortNative I.D₀)) := by
  rw [L.decOf_flat_eq f (I.col e)]
  exact Submodule.smul_mem _ _ (odd_decoded_replica I e f hf)

end CarrierLetters

end Decoded

end SymPlGH.Decision.Compile.Bal.OddCol
