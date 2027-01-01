module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedPairCups
public import SymPlGH.Evaluation.Odd.Record.Wire.WireFusedLetters
public import SymPlGH.Evaluation.Odd.Record.LegsX.MemberFusedCups

/-!
# The cups of the fused letters carried to the wire words (Lemma 15.17)

Lemma 15.17 (the pairs `V^v V` fused into letters, with the nested cups of their words, the cap of the dual being
the adjoint of the cup; the mate on the dual pair by bending through the cup of the pair; the fused letters
identified with the wire words).

The fused letters are their own duals. The cup of the fused letter of the left shore, carried by the matching of
coordinates with the wire word `[wireDual, wire]`, is the nested cup of the wire word: the cup of `wireDual` with the
cup of `wire` inside it (`ResolvedChargedData.fusedWireIso_cup`). The cup of the fused letter of the right shore,
carried by the source identification with `[wireDual, wire]`, is the nested cup of that word, for a unitary source:
the conjugate source on the outer pair and the source on the inner pair cancel (`fusedSourceIso_cup`). On the opened
words these are the cups of the nested pairings of the fused pair words with themselves
(`fusedSelfPairing_coevaluation_fused0`, `fusedSelfPairing_coevaluation_fused1`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section Perm

variable {K : Type*} [CommRing K] {α β γ δ ε ζ : Type*} [Fintype β] [Fintype δ] [Fintype ζ] [DecidableEq α]
  [DecidableEq γ]

/-- **A Kronecker product of two matchings of coordinates applied to a column reindexes it.** -/
theorem kron_perm_mul (e : β ≃ α) (e' : δ ≃ γ) (a : ε ≃ α × γ) (b : ζ ≃ β × δ) (c : Matrix ζ Unit K) :
    ((Matrix.of fun x y => if x = e y then (1 : K) else 0) ⊗ₖ
        (Matrix.of fun x y => if x = e' y then (1 : K) else 0)).submatrix a b * c =
      c.submatrix (fun z => b.symm (e.symm (a z).1, e'.symm (a z).2)) id := by
  ext z u
  rw [Matrix.mul_apply, ← b.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, Equiv.apply_symm_apply, id,
    ite_mul, one_mul, zero_mul]
  refine (Finset.sum_eq_single (e.symm (a z).1) (fun p _ hp => ?_) (fun h => absurd (Finset.mem_univ _) h)).trans ?_
  · refine Finset.sum_eq_zero fun q _ => ?_
    split_ifs with h <;> first | exact absurd (by rw [h, Equiv.symm_apply_apply]) hp | rfl
  · refine (Finset.sum_eq_single (e'.symm (a z).2) (fun q _ hq => ?_)
      (fun h => absurd (Finset.mem_univ _) h)).trans ?_
    · split_ifs with h h'
      · exact absurd (by rw [h', Equiv.symm_apply_apply]) hq
      · rfl
      · rfl
    · simp only [Equiv.apply_symm_apply, ite_true]

/-- **The nested cup of two letters as a column**: the outer cup on the first and the last coordinate, the inner cup
on the middle two. -/
theorem nested_kron_mul {n : ℕ} {dim : Fin n → ℕ} (x x' y y' : Fin n)
    (C : Matrix (WordIdx dim [y, y']) (WordIdx dim []) K)
    (C' : Matrix (WordIdx dim ([x] ++ ([] ++ [x']))) (WordIdx dim []) K) :
    ((1 : Matrix (WordIdx dim [x]) (WordIdx dim [x]) K) ⊗ₖ
        ((C ⊗ₖ (1 : Matrix (WordIdx dim [x']) (WordIdx dim [x']) K)).submatrix (appendEquiv dim [y, y'] [x'])
          (appendEquiv dim [] [x']))).submatrix (appendEquiv dim [x] ([y, y'] ++ [x']))
        (appendEquiv dim [x] ([] ++ [x'])) * C' =
      Matrix.of fun (z : WordIdx dim ([x] ++ ([y, y'] ++ [x']))) (_ : WordIdx dim []) =>
        C' (z.1, (z.2.2.2.1, ())) () * C (z.2.1, (z.2.2.1, ())) () := by
  ext ⟨z₁, z₂, z₃, z₄, ⟨⟩⟩ ⟨⟩
  rw [Matrix.mul_apply]
  change ∑ j : Fin (dim x) × Fin (dim x') × Unit, _ = _
  simp only [Fintype.sum_prod_type, Fintype.sum_unique]
  change ∑ a : Fin (dim x), ∑ b : Fin (dim x'),
      (1 : Matrix (WordIdx dim [x]) (WordIdx dim [x]) K) (z₁, ()) (a, ()) *
        (C (z₂, (z₃, ())) () * (1 : Matrix (WordIdx dim [x']) (WordIdx dim [x']) K) (z₄, ()) (b, ())) *
        C' (a, (b, ())) () = C' (z₁, (z₄, ())) () * C (z₂, (z₃, ())) ()
  simp only [Matrix.one_apply, Prod.mk.injEq, and_true, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact mul_comm _ _

omit [DecidableEq α] [DecidableEq γ] in
/-- **A Kronecker product of two matrices applied to a column**, entrywise. -/
theorem kron_submatrix_mul_apply (A : Matrix α β K) (A' : Matrix γ δ K)
    (a : ε ≃ α × γ) (b : ζ ≃ β × δ) (c : Matrix ζ Unit K) (z : ε) (u : Unit) :
    ((A ⊗ₖ A').submatrix a b * c) z u = ∑ p, ∑ q, A (a z).1 p * A' (a z).2 q * c (b.symm (p, q)) u := by
  rw [Matrix.mul_apply, ← b.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.apply_symm_apply]

/-- The product of two indicators is symmetric in each equation. -/
theorem indicator_mul_symm {n : ℕ} (a b c d : Fin n) :
    ((if a = d then 1 else 0) * (if b = c then 1 else 0) : ℂ) =
      (if d = a then 1 else 0) * (if c = b then 1 else 0) :=
  congrArg₂ (· * ·) (if_congr eq_comm rfl rfl) (if_congr eq_comm rfl rfl)

/-- **The nested pairing sum of a unitary matrix**: the conjugate of `U` on the outer pair and `U` on the inner pair of
a nested cup of coordinates give the nested cup. -/
theorem unitary_nested_sum {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ} (hU : U * Uᴴ = 1) (z₁ z₂ z₃ z₄ : Fin n) :
    ∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂, (if b₂ = a₁ then 1 else 0) * ((if b₁ = a₂ then 1 else 0) *
        (star (U z₁ a₁) * U z₂ a₂ * (star (U z₃ b₁) * U z₄ b₂))) =
      ((if z₄ = z₁ then 1 else 0) * (if z₃ = z₂ then 1 else 0) : ℂ) := by
  have h1 := congrFun (congrFun hU z₄) z₁
  have h2 := congrFun (congrFun hU z₂) z₃
  rw [Matrix.mul_apply] at h1 h2
  simp only [Matrix.conjTranspose_apply, Matrix.one_apply] at h1 h2
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  calc (∑ a₁ : Fin n, ∑ a₂ : Fin n, star (U z₁ a₁) * U z₂ a₂ * (star (U z₃ a₂) * U z₄ a₁) : ℂ)
      = (∑ a₁, U z₄ a₁ * star (U z₁ a₁)) * ∑ a₂, U z₂ a₂ * star (U z₃ a₂) := by
        rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        rw [h1, h2]
        by_cases ha : z₄ = z₁ <;> by_cases hb : z₂ = z₃ <;> simp [ha, hb, eq_comm]

end Perm

namespace ResolvedChargedData

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
  {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd) (E : X.ExtendedReaders)
  (laws : (X.adjoinWireDatum E false).Laws)

/-- **The identification of the fused letter of the left shore carries its cup to the nested cup of the wire word**
`[wireDual, wire]`. -/
theorem fusedWireIso_cup :
    RecordDatum.ocomp laws (RecordDatum.otensor laws (X.fusedWireIso E laws) (X.fusedWireIso E laws))
        (RecordDatum.ocup laws _) =
      RecordDatum.ocomp laws (RecordDatum.otensor laws (RecordDatum.oid laws [RecordDatum.wireDual])
        (RecordDatum.otensor laws (RecordDatum.ocup laws RecordDatum.wire)
          (RecordDatum.oid laws [RecordDatum.wire])))
        (RecordDatum.ocup laws RecordDatum.wireDual) := by
  rw [fusedWireIso, RecordDatum.permOMap, RecordDatum.ocup, RecordDatum.ocup, RecordDatum.ocup,
    RecordDatum.oid_eq_ocomplete, RecordDatum.oid_eq_ocomplete, RecordDatum.otensor_ocomplete,
    RecordDatum.otensor_ocomplete, RecordDatum.otensor_ocomplete]
  erw [RecordDatum.ocomp_ocomplete, RecordDatum.ocomp_ocomplete]
  congr 1
  erw [kron_perm_mul, nested_kron_mul]
  ext ⟨z₁, z₂, z₃, z₄, ⟨⟩⟩ ⟨⟩
  apply X.L.complexEmbedding.injective
  have hl := LegsX.fusedCup_apply X E.srt E.rs E.readerL 0 ((X.fusedCoord E 0).symm (z₁, z₂, ()))
    ((X.fusedCoord E 0).symm (z₃, z₄, ()))
  change X.L.complexEmbedding ((X.fusedSys E.srt E.rs E.readerL).cup (0 : Fin 2) ((X.fusedCoord E 0).symm (z₁, z₂, ()),
    ((X.fusedCoord E 0).symm (z₃, z₄, ()), ())) ()) = _
  refine hl.trans ?_
  erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  simp only [LegsX.pairCupMat]
  change _ = X.L.complexEmbedding ((X.fusedWireSys E.srt E.rs E.readerL false).xcup RecordDatum.wireDual
      (z₁, (z₄, ())) () *
    (X.fusedWireSys E.srt E.rs E.readerL false).xcup RecordDatum.wire (z₂, (z₃, ())) ())
  rw [map_mul]
  erw [LegsX.base_cup_apply, LegsX.base_cup_apply]
  exact indicator_mul_symm _ _ _ _

end ResolvedChargedData

namespace ResolvedChargedData

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  (R : Cd.FrameResolution k) {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {pts : ∀ c, SortPoints R.toSlotFrame (letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin qP)}
  (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort
    (pointReaders R.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (laws : (X.adjoinWireDatum E false).Laws)

/-- **The identification of the fused letter of the right shore carries its cup to the nested cup of the wire word**
`[wireDual, wire]`, for a unitary source. -/
theorem fusedSourceIso_cup {U : Matrix (Fin qP) (Fin qP) ℂ} (hU : U * Uᴴ = 1) {UL : Matrix (Fin qP) (Fin qP) X.L.K}
    (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = U i j) :
    RecordDatum.ocomp laws (RecordDatum.otensor laws (X.fusedSourceIso R E laws UL) (X.fusedSourceIso R E laws UL))
        (RecordDatum.ocup laws _) =
      RecordDatum.ocomp laws (RecordDatum.otensor laws (RecordDatum.oid laws [RecordDatum.wireDual])
        (RecordDatum.otensor laws (RecordDatum.ocup laws RecordDatum.wire)
          (RecordDatum.oid laws [RecordDatum.wire])))
        (RecordDatum.ocup laws RecordDatum.wireDual) := by
  rw [fusedSourceIso, RecordDatum.ocup, RecordDatum.ocup, RecordDatum.ocup,
    RecordDatum.oid_eq_ocomplete, RecordDatum.oid_eq_ocomplete, RecordDatum.otensor_ocomplete,
    RecordDatum.otensor_ocomplete, RecordDatum.otensor_ocomplete]
  erw [RecordDatum.ocomp_ocomplete, RecordDatum.ocomp_ocomplete]
  congr 1
  erw [nested_kron_mul]
  ext ⟨z₁, z₂, z₃, z₄, ⟨⟩⟩ ⟨⟩
  erw [kron_submatrix_mul_apply (β := WordIdx (X.adjoinWireDatum E false).letterDim
    [RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (1 : Fin 2)])
    (δ := WordIdx (X.adjoinWireDatum E false).letterDim
      [RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (1 : Fin 2)])]
  apply X.L.complexEmbedding.injective
  have hterm : ∀ (a a' : WordIdx (X.adjoinWireDatum E false).letterDim [RecordDatum.wireDual, RecordDatum.wire])
      (w w' : Fin qP × (Fin qP × Unit)),
      X.L.complexEmbedding (X.fusedSourceMat R E UL a ((X.fusedSourceEquiv R E).symm w) *
        X.fusedSourceMat R E UL a' ((X.fusedSourceEquiv R E).symm w') *
        (X.adjoinWireDatum E false).cup (RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (1 : Fin 2))
          ((appendEquiv (X.adjoinWireDatum E false).letterDim
            [RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (1 : Fin 2)]
            [RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (1 : Fin 2)]).symm
            ((X.fusedSourceEquiv R E).symm w, (X.fusedSourceEquiv R E).symm w')) ()) =
        (if w'.2.1 = w.1 then 1 else 0) * ((if w'.1 = w.2.1 then 1 else 0) *
          (star (U a.1 w.1) * U a.2.1 w.2.1 * (star (U a'.1 w'.1) * U a'.2.1 w'.2.1))) := by
    intro a a' w w'
    have hl := LegsX.fusedCup_apply X E.srt E.rs E.readerL 1 ((X.fusedCoord E 1).symm w) ((X.fusedCoord E 1).symm w')
    have hidx : (appendEquiv (X.adjoinWireDatum E false).letterDim
        [RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (1 : Fin 2)]
        [RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (1 : Fin 2)]).symm
        ((X.fusedSourceEquiv R E).symm w, (X.fusedSourceEquiv R E).symm w') =
        ((X.fusedCoord E 1).symm w, ((X.fusedCoord E 1).symm w', ())) := rfl
    have hS : ∀ (b : WordIdx (X.adjoinWireDatum E false).letterDim [RecordDatum.wireDual, RecordDatum.wire])
        (y : Fin qP × (Fin qP × Unit)),
        X.L.complexEmbedding (X.fusedSourceMat R E UL b ((X.fusedSourceEquiv R E).symm y)) =
          star (U b.1 y.1) * U b.2.1 y.2.1 := by
      intro b y
      obtain ⟨b₀, b₁, ⟨⟩⟩ := b
      change X.L.complexEmbedding ((UL.map (X.adjoinWireDatum E false).conj) b₀
        (X.fusedCoord E 1 ((X.fusedCoord E 1).symm y)).1 * UL b₁ (X.fusedCoord E 1 ((X.fusedCoord E 1).symm y)).2.1) = _
      erw [Equiv.apply_symm_apply, map_mul, Matrix.map_apply, laws.conj_embedding, hUL, hUL]
      rfl
    rw [map_mul, map_mul, hS, hS, hidx]
    have hc : X.L.complexEmbedding ((X.adjoinWireDatum E false).cup
        (RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (1 : Fin 2))
        ((X.fusedCoord E 1).symm w, ((X.fusedCoord E 1).symm w', ())) ()) =
        (if w'.2.1 = w.1 then 1 else 0) * (if w'.1 = w.2.1 then 1 else 0) := by
      refine hl.trans ?_
      erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      simp only [LegsX.pairCupMat]
      exact indicator_mul_symm _ _ _ _
    erw [hc]
    ring
  rw [map_sum, ← (X.fusedSourceEquiv R E).symm.sum_comp]
  simp only [map_sum]
  rw [Finset.sum_congr rfl (fun w _ => ((X.fusedSourceEquiv R E).symm.sum_comp _).symm)]
  simp only [hterm, Fintype.sum_prod_type, Fintype.sum_unique]
  refine (unitary_nested_sum hU _ _ _ _).trans ?_
  change _ = X.L.complexEmbedding ((X.fusedWireSys E.srt E.rs E.readerL false).xcup RecordDatum.wireDual
      (z₁, (z₄, ())) () *
    (X.fusedWireSys E.srt E.rs E.readerL false).xcup RecordDatum.wire (z₂, (z₃, ())) ())
  rw [map_mul]
  erw [LegsX.base_cup_apply, LegsX.base_cup_apply]
  rfl

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
