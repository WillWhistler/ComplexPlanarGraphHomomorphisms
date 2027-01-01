module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreStripsLift
public import SymPlGH.Even.Direct.Compile.CompileCupNatural
public import SymPlGH.Evaluation.Odd.Record.Cap.CapKernelCaps
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedReindex

/-!
# The genuine cups and caps of the route are natural at the typed datum

Section 13 (a genuine cup or cap is read by the inverse rule and needs no nontrivial list). A
genuine bend uses the inverse permutation, so the cup of a letter has no change of sort (Section 13); the
genuine cups and caps are natural for every passage and its mate (Theorem 14.1 and Lemma 13.19).

An untyped coupon read at a right lift is natural at the typed datum when the twist of its node is trivial and its
matrix, read on the typed words at the lifts of its words, is the matrix of a natural coupon of the typed datum
(`liftNatural_of_table`): the passages through the untyped words at their lifts are the passages of the typed datum
through the typed words, renumbered (`LiftedLetters.wordPassageAt_eq_reindex`), and renumbering the coordinates of the
words commutes with the conjugation (`conjugate_reindex`) and with left multiplication. The genuine cup of an untyped
letter is read at every right lift as the genuine cup of its typed letter, which is natural; so are the caps. This
holds for every coupon whose matrix has the entries of a genuine cup or cap (`liftNatural_of_cupTable`,
`liftNatural_of_capTable`), in particular for the genuine cups and caps of the route (`routeLiftNatural_datumCup`,
`routeLiftNatural_datumCap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-! ## Renumbering and left multiplication -/

section Renumber

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {Y V Y' V' : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V] [Fintype Y'] [DecidableEq Y']
  [Fintype V'] [DecidableEq V']

omit [Fintype Λ] [DecidableEq Λ] [Fintype Y] [Fintype Y'] in
/-- The identity of a renumbered word beside a matrix of the reference is the renumbered identity. -/
theorem kron_one_renum (A : Matrix Λ Λ 𝕜) (e : Y' ≃ Y) :
    A ⊗ₖ (1 : Matrix Y' Y' 𝕜) = (A ⊗ₖ (1 : Matrix Y Y 𝕜)).submatrix (renumRow e) (renumRow e) := by
  ext ⟨a, y⟩ ⟨b, y'⟩
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, renumRow, Prod.map, id_eq,
    e.injective.eq_iff]

omit [DecidableEq Λ] in
/-- **A renumbered opened map commuting with left multiplication beside the identity still commutes.** -/
theorem renum_comm {N : Matrix (Λ × V) (Λ × Y) 𝕜} (A : Matrix Λ Λ 𝕜) (eV : V' ≃ V) (eY : Y' ≃ Y)
    (h : N * (A ⊗ₖ (1 : Matrix Y Y 𝕜)) = (A ⊗ₖ (1 : Matrix V V 𝕜)) * N) :
    N.submatrix (renumRow eV) (renumRow eY) * (A ⊗ₖ (1 : Matrix Y' Y' 𝕜)) =
      (A ⊗ₖ (1 : Matrix V' V' 𝕜)) * N.submatrix (renumRow eV) (renumRow eY) := by
  rw [kron_one_renum A eY, kron_one_renum A eV,
    show (renumRow eY : Λ × Y' → Λ × Y) = Equiv.prodCongr (Equiv.refl Λ) eY from rfl,
    show (renumRow eV : Λ × V' → Λ × V) = Equiv.prodCongr (Equiv.refl Λ) eV from rfl,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, h]

end Renumber

/-- The entries of a matrix equal by `HEq` to one read from a table are read from the same table. -/
theorem entries_eq_of_heq_idx {K : Type} {n : ℕ} {d : Fin n → ℕ} {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v')
    {M : Matrix (WordIdx d v) (WordIdx d u) K} {M' : Matrix (WordIdx d v') (WordIdx d u') K} (h : HEq M M')
    (F : List ℕ → List ℕ → K) (hF : ∀ o i, M' o i = F (idxList d v' o) (idxList d u' i)) :
    ∀ o i, M o i = F (idxList d v o) (idxList d u i) := by
  subst hu hv
  rw [eq_of_heq h]
  exact hF

/-! ## Naturality at a lift from a natural coupon of the typed datum -/

section Lift

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  (laws : R.Laws) {S : CouponSignature n}
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (B : H → Matrix R.Reg R.Reg L.K)

/-- **An untyped coupon is natural at a lift when it is read as a natural coupon of the typed datum** (Section 13): if
the twist of its node at the right lift `ρ` is trivial and a natural coupon `c` of the typed datum lies between the
typed words of its words at their lifts, with the entries of the same table, then its conjugate by the passages at the
lifts commutes with left multiplication. -/
theorem liftNatural_of_table (ρ : H) (k : Fin S.coupons) (hB : B (nodeTwist T.σ (S.input k) (S.output k) ρ) = 1)
    (c : Fin R.signature.coupons) (hc : R.NaturalCoupon laws c) {tu tv : List (Fin R.letters)}
    (hin : R.signature.input c = tu) (hout : R.signature.output c = tv)
    {Mc : Matrix (WordIdx R.letterDim tv) (WordIdx R.letterDim tu) L.K} (hMc : HEq (R.signatureMat c) Mc)
    (hu : tu = T.word (S.input k) (leftLift T.σ (S.input k) ρ))
    (hv : tv = T.word (S.output k) (leftLift T.σ (S.output k) ρ))
    (F : List ℕ → List ℕ → L.K)
    (hMcF : ∀ o i, Mc o i = F (idxList R.letterDim tv o) (idxList R.letterDim tu i))
    (hkF : ∀ o i, mat k o i = F (idxList T.dim (S.output k) o) (idxList T.dim (S.input k) i)) :
    R.LiftNatural laws T.dim T.σ (T.passage laws) mat B ρ k := by
  have hnat : ∀ x, conjugate (wordPassage (R.refPassage laws) tu) (wordPassage (R.refPassage laws) tv) Mc *
      (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim tu) (WordIdx R.letterDim tu) L.K)) =
      (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim tv) (WordIdx R.letterDim tv) L.K)) *
        conjugate (wordPassage (R.refPassage laws) tu) (wordPassage (R.refPassage laws) tv) Mc := by
    subst hin hout
    rw [← eq_of_heq hMc]
    exact hc
  subst hu hv
  have hM : mat k = Mc.submatrix (T.wordEquiv (S.output k) (leftLift T.σ (S.output k) ρ)).symm
      (T.wordEquiv (S.input k) (leftLift T.σ (S.input k) ρ)).symm := by
    ext o i
    rw [Matrix.submatrix_apply, hMcF, hkF,
      ← T.idxList_wordEquiv (S.output k) (leftLift T.σ (S.output k) ρ)
        ((T.wordEquiv (S.output k) (leftLift T.σ (S.output k) ρ)).symm o),
      ← T.idxList_wordEquiv (S.input k) (leftLift T.σ (S.input k) ρ)
        ((T.wordEquiv (S.input k) (leftLift T.σ (S.input k) ρ)).symm i),
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  unfold RecordDatum.LiftNatural RecordDatum.TwistedBy
  rw [hB]
  intro x
  rw [Matrix.one_mulVec, T.wordPassageAt_eq_reindex laws (S.input k) (leftLift T.σ (S.input k) ρ),
    T.wordPassageAt_eq_reindex laws (S.output k) (leftLift T.σ (S.output k) ρ), hM, conjugate_reindex]
  exact renum_comm _ _ _ (hnat x)

end Lift

/-! ## The genuine cups and caps of the route -/

/-- The entries of a genuine cup on its index lists. -/
def cupTable {K : Type} [Zero K] [One K] : List ℕ → List ℕ → K
  | [p, q], [] => if p = q then 1 else 0
  | _, _ => 0

/-- The entries of a genuine cap on its index lists. -/
def capTable {K : Type} [Zero K] [One K] : List ℕ → List ℕ → K
  | [], [p, q] => if p = q then 1 else 0
  | _, _ => 0

section RouteTable

variable {R : Type} [Fintype R] [DecidableEq R] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} (C : EvenDatumCore K' e (typedNames R names) (typedDimOf dimOf))
  {L : ExactFieldPresentation} (f : ℂ → L.K) (conj : L.K →+* L.K) (s : Letter → Equiv.Perm R)
  (laws : (C.datum f conj).Laws) (A : Equiv.Perm R → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  {S : CouponSignature (2 * names.length)}
  (mat : ∀ k, Matrix (WordIdx (routeLifted C f conj s).dim (S.output k))
    (WordIdx (routeLifted C f conj s).dim (S.input k)) L.K)

/-- **The permutation of the dual of a letter times that of the letter is `1`.** -/
theorem routeLifted_σ_dualAt_mul (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (b : Fin (2 * names.length)) :
    (routeLifted C f conj s).σ (dualAt b) * (routeLifted C f conj s).σ b = 1 := by
  change s (untypedLetter (dualAt b)) * s (untypedLetter b) = 1
  rw [untypedLetter_dualAt]
  have hm := mate (untypedLetter b)
  simp only [dualLetter] at hm ⊢
  rw [hm, inv_mul_cancel]

/-- **The permutation of a letter times that of its dual is `1`.** -/
theorem routeLifted_σ_mul_dualAt (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (b : Fin (2 * names.length)) :
    (routeLifted C f conj s).σ b * (routeLifted C f conj s).σ (dualAt b) = 1 := by
  have h := routeLifted_σ_dualAt_mul C f conj s mate (dualAt b)
  rwa [EvenDatumCore.dualAt_dualAt] at h

/-- **A coupon read as a genuine cup is natural at the typed datum** (Section 13 and Theorem 14.1): a coupon from the
empty word to the pair word `b b^∨` whose matrix has the entries of a genuine cup is, at every right lift, the genuine
cup of its typed letter. -/
theorem liftNatural_of_cupTable (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (hA1 : A 1 = 1)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (k : Fin S.coupons) (b : Fin (2 * names.length))
    (hin : S.input k = []) (hout : S.output k = [b, dualAt b])
    (hk : ∀ o i, mat k o i = cupTable (idxList (routeLifted C f conj s).dim (S.output k) o)
      (idxList (routeLifted C f conj s).dim (S.input k) i))
    (ρ : Equiv.Perm R) :
    (C.datum f conj).LiftNatural laws (routeLifted C f conj s).dim (routeLifted C f conj s).σ
      ((routeLifted C f conj s).passage laws) mat A ρ k := by
  let T := routeLifted C f conj s
  have hlv : leftLift T.σ [b, dualAt b] ρ = ρ := by
    have hperm : wordPerm T.σ [b, dualAt b] = 1 := by
      simp only [wordPerm]
      rw [one_mul]
      exact routeLifted_σ_dualAt_mul C f conj s mate b
    rw [leftLift, hperm, inv_one, one_mul]
  have htw : nodeTwist T.σ [] [b, dualAt b] ρ = 1 := by
    unfold nodeTwist
    rw [hlv, leftLift_nil, inv_mul_cancel]
  refine liftNatural_of_table T laws mat A ρ k ?_ (datumCup (C.datum f conj) (T.lo ρ b))
    (naturalCoupon_datumCup laws (T.lo ρ b)) (datumCup_input _ (T.lo ρ b)) (datumCup_output _ (T.lo ρ b))
    (RecordDatum.heq_signatureMat_datumCup (T.lo ρ b)) ?_ ?_ cupTable ?_ hk
  · rw [hin, hout, htw, hA1]
  · rw [hin]
    rfl
  · rw [hout, hlv]
    change [T.lo ρ b, (C.datum f conj).dual (T.lo ρ b)] = [T.lo ρ b, T.lo (T.σ b * ρ) (dualAt b)]
    rw [routeLifted_dual C s mate ρ b]
  · rintro ⟨x, y, ⟨⟩⟩ ⟨⟩
    rw [C.cupsGenuine hf]
    simp [idxList, cupTable]

/-- **A coupon read as a genuine cap is natural at the typed datum** (Section 13 and Theorem 14.1): a coupon from the
pair word `b^∨ b` to the empty word whose matrix has the entries of a genuine cap is, at every right lift, the genuine
cap of its typed letter. -/
theorem liftNatural_of_capTable (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (hA1 : A 1 = 1)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (k : Fin S.coupons) (b : Fin (2 * names.length))
    (hin : S.input k = [dualAt b, b]) (hout : S.output k = [])
    (hk : ∀ o i, mat k o i = capTable (idxList (routeLifted C f conj s).dim (S.output k) o)
      (idxList (routeLifted C f conj s).dim (S.input k) i))
    (ρ : Equiv.Perm R) :
    (C.datum f conj).LiftNatural laws (routeLifted C f conj s).dim (routeLifted C f conj s).σ
      ((routeLifted C f conj s).passage laws) mat A ρ k := by
  let T := routeLifted C f conj s
  have hdd : T.σ b * T.σ (dualAt b) = 1 := routeLifted_σ_mul_dualAt C f conj s mate b
  have hlu : leftLift T.σ [dualAt b, b] ρ = ρ := by
    have hperm : wordPerm T.σ [dualAt b, b] = 1 := by
      simp only [wordPerm]
      rw [one_mul]
      exact hdd
    rw [leftLift, hperm, inv_one, one_mul]
  have htw : nodeTwist T.σ [dualAt b, b] [] ρ = 1 := by
    unfold nodeTwist
    rw [hlu, leftLift_nil, inv_mul_cancel]
  have hσ : T.σ b * (T.σ (dualAt b) * ρ) = ρ := by
    rw [← mul_assoc, hdd, one_mul]
  refine liftNatural_of_table T laws mat A ρ k ?_ (datumCap (C.datum f conj) (T.lo (T.σ (dualAt b) * ρ) b))
    (naturalCoupon_datumCap laws (T.lo (T.σ (dualAt b) * ρ) b))
    (datumCap_input _ (T.lo (T.σ (dualAt b) * ρ) b)) (datumCap_output _ (T.lo (T.σ (dualAt b) * ρ) b))
    (RecordDatum.heq_signatureMat_datumCap (T.lo (T.σ (dualAt b) * ρ) b)) ?_ ?_ capTable ?_ hk
  · rw [hin, hout, htw, hA1]
  · rw [hin, hlu]
    change [(C.datum f conj).dual (T.lo (T.σ (dualAt b) * ρ) b), T.lo (T.σ (dualAt b) * ρ) b] =
      [T.lo ρ (dualAt b), T.lo (T.σ (dualAt b) * ρ) b]
    rw [routeLifted_dual C s mate _ b, hσ]
  · rw [hout]
    rfl
  · rintro ⟨⟩ ⟨x, y, ⟨⟩⟩
    rw [C.capsGenuine hf]
    simp [idxList, capTable]

end RouteTable

section Route

variable {L : ExactFieldPresentation} {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {V : Type} [Fintype V] [DecidableEq V]
  {TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf)}
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} {f : ℂ → L.K} {conj : L.K →+* L.K}
  {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}

/-- The lifts of a letter and its dual multiply to one. -/
theorem routeLifted_σ_dual' (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (b : Fin (2 * κ.names.length)) :
    (routeLifted TD f conj s).σ b * (routeLifted TD f conj s).σ (dualAt b) = 1 :=
  routeLifted_σ_mul_dualAt TD f conj s mate b

/-- **The genuine cups of the route are natural at the typed datum** (Section 13 and Theorem 14.1): at every right
lift the genuine cup of an untyped letter is the genuine cup of its typed letter. -/
theorem routeLiftNatural_datumCup (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (hB1 : B 1 = 1)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (hfT : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z) (b : Fin (2 * κ.names.length)) :
    RouteLiftNatural TD C f conj s laws B (datumCup (C.datum f conj) b) :=
  liftNatural_of_cupTable TD f conj s laws B (routeMat C f conj) mate hB1 hfT (datumCup (C.datum f conj) b) b
    (datumCup_input (C.datum f conj) b) (datumCup_output (C.datum f conj) b)
    (entries_eq_of_heq_idx (d := (routeLifted TD f conj s).dim) (M' := (C.datum f conj).cup b)
      (datumCup_input (C.datum f conj) b) (datumCup_output (C.datum f conj) b)
      (RecordDatum.heq_signatureMat_datumCup (R := C.datum f conj) b) cupTable
      (by
        rintro ⟨x, y, ⟨⟩⟩ ⟨⟩
        exact (C.cupsGenuine hf b x y).trans (by simp [idxList, cupTable])))

/-- **The genuine caps of the route are natural at the typed datum** (Section 13 and Theorem 14.1). -/
theorem routeLiftNatural_datumCap (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (hB1 : B 1 = 1)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (hfT : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z) (b : Fin (2 * κ.names.length)) :
    RouteLiftNatural TD C f conj s laws B (datumCap (C.datum f conj) b) :=
  liftNatural_of_capTable TD f conj s laws B (routeMat C f conj) mate hB1 hfT (datumCap (C.datum f conj) b) b
    (datumCap_input (C.datum f conj) b) (datumCap_output (C.datum f conj) b)
    (entries_eq_of_heq_idx (d := (routeLifted TD f conj s).dim) (M' := (C.datum f conj).cap b)
      (datumCap_input (C.datum f conj) b) (datumCap_output (C.datum f conj) b)
      (RecordDatum.heq_signatureMat_datumCap (R := C.datum f conj) b) capTable
      (by
        rintro ⟨⟩ ⟨x, y, ⟨⟩⟩
        exact (C.capsGenuine hf b x y).trans (by simp [idxList, capTable])))

end Route

end SymPlGH.Record.Direct
