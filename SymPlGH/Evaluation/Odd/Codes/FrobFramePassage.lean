module

public import SymPlGH.Evaluation.Odd.Codes.FrobCarrierCable
public import SymPlGH.Evaluation.Odd.Codes.FrobLinePass

/-!
# The passage of the frame through a carrier

Lemma 13.19 (the passage of the frame through a carrier is the cable of the code passages
restricted to the regular range, the laws following by cabling and restricting when the passages respect the
generating operations; moving `γ_i(d)` from the left to the right of `Y` by `c_Y` equals passing `d`
through `Y` and merging it into that same slot there), Lemma 13.27 (the cables intertwine the slot action).

* `passCompress`: the compression `(1 ⊗ ιᴴ) c (ι ⊗ 1)` of a passage `c` to coordinates `ι`; unitary when `c` is unitary
  and commutes with the range projection (`passCompress_unitary`); natural for the compressions of the maps that `c`
  passes (`passCompress_natural`, `passCompress_natural_source`, `passCompress_natural_target`); the compression of a
  successive passage is the successive passage of the compressions (`passCompress_successive`); the laws in entries
  (`passNatural_apply`, `passNatural_unit_apply`, `passNatural_successive_apply`).
* `Carrier.linePassage`: the passage of a code line through a carrier.
* `Coords.framePass`: the passage of the frame through a carrier, the cable of the carrier over the frame word; it
  passes the regular projection, the product and the unit of the frame code, the slot exchanges and the slot
  embeddings (`framePass_regular`, `framePass_mul`, `framePass_unit`, `framePass_exch`, `framePass_gmat`).
* `FrameResolution.carrierPass`: the passage of the regular frame in the coordinates of a resolution, with its laws
  (`carrierPass_unitary`, `carrierPass_mul`, `carrierPass_unit`, `carrierPass_slotAction`) and the passage of a merged
  line (`carrierPass_image`); `FrameResolution.carrierLetters`: the letters of the resolved frame given by a family of
  carriers.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory Matrix SymPlGH.CopyPartition
open SymPlGH.Evaluation.Frames (frameStateCol mergeRight ResolvedLetters typedSlotPerm)
open SymPlGH.Evaluation.Odd.Chains (basisCol)
open scoped Matrix Kronecker

/-- A sum over a sigma type whose terms vanish off one fibre is the sum over that fibre. -/
theorem sum_sigma_of_ne {ι : Type} [Fintype ι] {β : ι → Type} [∀ i, Fintype (β i)] {M : Type} [AddCommMonoid M]
    (i : ι) {f : (Σ i, β i) → M} (hf : ∀ c, c.1 ≠ i → f c = 0) : ∑ c, f c = ∑ b, f ⟨i, b⟩ := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single i]
  · intro j _ hj
    exact Finset.sum_eq_zero fun b _ => hf ⟨j, b⟩ hj
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- The basis column at `i` is the column of the identity. -/
theorem basisCol_eq_colAt {I : Type} [DecidableEq I] (i : I) : basisCol i = colAt (1 : Matrix I I ℂ) i := by
  ext j ⟨⟩
  simp [basisCol, colAt, Matrix.one_apply]

section Compression

variable {Y U K : Type} [Fintype Y] [DecidableEq Y] [Fintype U]

/-- **The compression of a passage** to coordinates `ι` of a subspace: `(1 ⊗ ιᴴ) c (ι ⊗ 1)`, at `((y', a'), (a, y))`. -/
def passCompress (ι : Matrix U K ℂ) (c : Matrix (Y × U) (U × Y) ℂ) : Matrix (Y × K) (K × Y) ℂ :=
  ((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) * c * (ι ⊗ₖ (1 : Matrix Y Y ℂ))

/-- Entries of the compression of a passage by an isometry `ι`. -/
theorem passCompress_apply (ι : Matrix U K ℂ) (c : Matrix (Y × U) (U × Y) ℂ) (y' : Y) (a' a : K) (y : Y) :
    passCompress ι c (y', a') (a, y) = ∑ u', ∑ u, star (ι u' a') * c (y', u') (u, y) * ι u a := by
  have h1 : ∀ j : U × Y, (((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) * c) (y', a') j = ∑ u', star (ι u' a') * c (y', u') j := by
    intro j
    rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
    simp only [kroneckerMap_apply, Matrix.one_apply, conjTranspose_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  rw [passCompress, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [h1, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Finset.sum_mul]
  exact Finset.sum_comm

/-- The blocks of a compressed passage are the compressed sums of the blocks. -/
theorem passageBlock_passCompress (ι : Matrix U K ℂ) (c : Matrix (Y × U) (U × Y) ℂ) (a' a : K) :
    passageBlock (passCompress ι c) a' a = ∑ w : U × U, (star (ι w.1 a') * ι w.2 a) • passageBlock c w.1 w.2 := by
  ext y' y
  simp only [passageBlock, passCompress_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun u _ => by ring

/-- **The compression of a successive passage is the successive passage of the compressions.** -/
theorem passCompress_successive {S L : Type} [Fintype S] (ιU : Matrix U K ℂ) (ιS : Matrix S L ℂ)
    (A : Matrix (Y × U) (U × Y) ℂ) (B : Matrix (Y × S) (S × Y) ℂ) :
    passCompress (ιU ⊗ₖ ιS) (successiveCablePassage A B) =
      successiveCablePassage (passCompress ιU A) (passCompress ιS B) := by
  have hb : ∀ (a' a : K) (b' b : L), passageBlock (passCompress (ιU ⊗ₖ ιS) (successiveCablePassage A B))
      (a', b') (a, b) = passageBlock (passCompress ιU A) a' a * passageBlock (passCompress ιS B) b' b := by
    intro a' a b' b
    rw [passageBlock_passCompress, passageBlock_passCompress, passageBlock_passCompress, ← scalar_block_product]
    refine Fintype.sum_equiv (Equiv.prodProdProdComm U S U S) _ _ fun ⟨⟨u', s'⟩, ⟨u, s⟩⟩ => ?_
    simp only [Equiv.prodProdProdComm_apply, kroneckerMap_apply, passageBlock_successiveCablePassage, star_mul']
    congr 1
    ring
  ext ⟨y', a', b'⟩ ⟨⟨a, b⟩, y⟩
  exact congrFun (congrFun (hb a' a b' b) y') y

/-- **A compressed passage is unitary** when the passage is unitary and commutes with the range projection of the
coordinates. -/
theorem passCompress_unitary [DecidableEq U] [Fintype K] [DecidableEq K] {ι : Matrix U K ℂ}
    {c : Matrix (Y × U) (U × Y) ℂ} (iso : ιᴴ * ι = 1) (hc : MatrixPassNatural c c (ι * ιᴴ)) (left : cᴴ * c = 1)
    (right : c * cᴴ = 1) :
    (passCompress ι c)ᴴ * passCompress ι c = 1 ∧ passCompress ι c * (passCompress ι c)ᴴ = 1 := by
  set A : Matrix (Y × K) (Y × U) ℂ := (1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ with hA
  set B : Matrix (U × Y) (K × Y) ℂ := ι ⊗ₖ (1 : Matrix Y Y ℂ) with hB
  have comm : c * ((ι * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ (ι * ιᴴ)) * c := hc
  have AA : Aᴴ * A = (1 : Matrix Y Y ℂ) ⊗ₖ (ι * ιᴴ) := by
    rw [hA, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose, ← mul_kronecker_mul,
      Matrix.one_mul]
  have AA' : A * Aᴴ = 1 := by
    rw [hA, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose, ← mul_kronecker_mul,
      Matrix.one_mul, iso, one_kronecker_one]
  have BB : B * Bᴴ = (ι * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ) := by
    rw [hB, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
  have BB' : Bᴴ * B = 1 := by
    rw [hB, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, iso, one_kronecker_one]
  have commAdj : cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ (ι * ιᴴ)) = ((ι * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * cᴴ := by
    have := congrArg Matrix.conjTranspose comm
    simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose] at this
    exact this.symm
  have unfold : passCompress ι c = A * c * B := rfl
  rw [unfold]
  constructor
  · rw [conjTranspose_mul, conjTranspose_mul]
    calc Bᴴ * (cᴴ * Aᴴ) * (A * c * B) = Bᴴ * (cᴴ * (Aᴴ * A)) * c * B := by
          simp only [Matrix.mul_assoc]
      _ = Bᴴ * (B * Bᴴ) * (cᴴ * c) * B := by
          rw [AA, commAdj, ← BB]
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [left, Matrix.mul_one, ← Matrix.mul_assoc, BB', Matrix.one_mul, BB']
  · rw [conjTranspose_mul, conjTranspose_mul]
    calc A * c * B * (Bᴴ * (cᴴ * Aᴴ)) = A * (c * (B * Bᴴ)) * cᴴ * Aᴴ := by
          simp only [Matrix.mul_assoc]
      _ = A * (Aᴴ * A) * (c * cᴴ) * Aᴴ := by
          rw [BB, comm, ← AA]
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [right, Matrix.mul_one, ← Matrix.mul_assoc, AA', Matrix.one_mul, AA']

/-- **The compression of the source of a natural passage** (to coordinates whose range projection the source
passes): natural for the map restricted to the coordinates. -/
theorem passCompress_natural_source {V : Type} [Fintype K] [DecidableEq K] [Fintype V] {ιU : Matrix U K ℂ}
    {src : Matrix (Y × U) (U × Y) ℂ} {tgt : Matrix (Y × V) (V × Y) ℂ} {M : Matrix V U ℂ} (isoU : ιUᴴ * ιU = 1)
    (hU : MatrixPassNatural src src (ιU * ιUᴴ)) (h : MatrixPassNatural src tgt M) :
    MatrixPassNatural (passCompress ιU src) tgt (M * ιU) := by
  have hU' : src * ((ιU * ιUᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ (ιU * ιUᴴ)) * src := hU
  have h' : tgt * (M ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ M) * src := h
  have e1 : ((1 : Matrix Y Y ℂ) ⊗ₖ (M * ιU)) * ((1 : Matrix Y Y ℂ) ⊗ₖ ιUᴴ) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ M) * ((1 : Matrix Y Y ℂ) ⊗ₖ (ιU * ιUᴴ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_assoc]
  have e2 : ((ιU * ιUᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * (ιU ⊗ₖ (1 : Matrix Y Y ℂ)) = ιU ⊗ₖ (1 : Matrix Y Y ℂ) := by
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc, isoU, Matrix.mul_one]
  have e3 : (M * ιU) ⊗ₖ (1 : Matrix Y Y ℂ) = (M ⊗ₖ (1 : Matrix Y Y ℂ)) * (ιU ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.mul_one]
  have hL : tgt * ((M * ιU) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ M) * src * (ιU ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [e3, ← Matrix.mul_assoc, h']
  have hR : ((1 : Matrix Y Y ℂ) ⊗ₖ (M * ιU)) * (((1 : Matrix Y Y ℂ) ⊗ₖ ιUᴴ) * src * (ιU ⊗ₖ (1 : Matrix Y Y ℂ))) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ M) * src * (ιU ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    calc _ = ((1 : Matrix Y Y ℂ) ⊗ₖ M) * (((1 : Matrix Y Y ℂ) ⊗ₖ (ιU * ιUᴴ)) * src) *
          (ιU ⊗ₖ (1 : Matrix Y Y ℂ)) := by
          simp only [← Matrix.mul_assoc]
          rw [e1]
      _ = ((1 : Matrix Y Y ℂ) ⊗ₖ M) * src * (((ιU * ιUᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * (ιU ⊗ₖ (1 : Matrix Y Y ℂ))) := by
          rw [← hU']
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [e2]
  show tgt * ((M * ιU) ⊗ₖ (1 : Matrix Y Y ℂ)) =
    ((1 : Matrix Y Y ℂ) ⊗ₖ (M * ιU)) * (((1 : Matrix Y Y ℂ) ⊗ₖ ιUᴴ) * src * (ιU ⊗ₖ (1 : Matrix Y Y ℂ)))
  rw [hL, hR]

/-- **The compression of the target of a natural passage** (to coordinates whose range projection the target
passes): natural for the map followed by the coordinates. -/
theorem passCompress_natural_target {S V L : Type} [Fintype S] [Fintype V] [Fintype L] [DecidableEq L]
    {ιV : Matrix V L ℂ} {src : Matrix (Y × S) (S × Y) ℂ} {tgt : Matrix (Y × V) (V × Y) ℂ} {M : Matrix V S ℂ}
    (isoV : ιVᴴ * ιV = 1) (hV : MatrixPassNatural tgt tgt (ιV * ιVᴴ)) (h : MatrixPassNatural src tgt M) :
    MatrixPassNatural src (passCompress ιV tgt) (ιVᴴ * M) := by
  have hV' : tgt * ((ιV * ιVᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ (ιV * ιVᴴ)) * tgt := hV
  have h' : tgt * (M ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ M) * src := h
  have e1 : (ιV ⊗ₖ (1 : Matrix Y Y ℂ)) * ((ιVᴴ * M) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((ιV * ιVᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * (M ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_assoc]
  have e2 : ((1 : Matrix Y Y ℂ) ⊗ₖ ιVᴴ) * ((1 : Matrix Y Y ℂ) ⊗ₖ (ιV * ιVᴴ)) = (1 : Matrix Y Y ℂ) ⊗ₖ ιVᴴ := by
    rw [← mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_assoc, isoV, Matrix.one_mul]
  have e3 : ((1 : Matrix Y Y ℂ) ⊗ₖ ιVᴴ) * ((1 : Matrix Y Y ℂ) ⊗ₖ M) = (1 : Matrix Y Y ℂ) ⊗ₖ (ιVᴴ * M) := by
    rw [← mul_kronecker_mul, Matrix.mul_one]
  show ((1 : Matrix Y Y ℂ) ⊗ₖ ιVᴴ) * tgt * (ιV ⊗ₖ (1 : Matrix Y Y ℂ)) * ((ιVᴴ * M) ⊗ₖ (1 : Matrix Y Y ℂ)) =
    ((1 : Matrix Y Y ℂ) ⊗ₖ (ιVᴴ * M)) * src
  calc ((1 : Matrix Y Y ℂ) ⊗ₖ ιVᴴ) * tgt * (ιV ⊗ₖ (1 : Matrix Y Y ℂ)) * ((ιVᴴ * M) ⊗ₖ (1 : Matrix Y Y ℂ))
      = ((1 : Matrix Y Y ℂ) ⊗ₖ ιVᴴ) * (tgt * ((ιV * ιVᴴ) ⊗ₖ (1 : Matrix Y Y ℂ))) * (M ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        rw [Matrix.mul_assoc _ (ιV ⊗ₖ (1 : Matrix Y Y ℂ)), e1]
        simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix Y Y ℂ) ⊗ₖ ιVᴴ) * ((1 : Matrix Y Y ℂ) ⊗ₖ (ιV * ιVᴴ)) * (tgt * (M ⊗ₖ (1 : Matrix Y Y ℂ))) := by
        rw [hV']
        simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix Y Y ℂ) ⊗ₖ (ιVᴴ * M)) * src := by
        rw [e2, h', ← Matrix.mul_assoc, e3]

/-- **The compression of a natural passage on both sides** (to coordinates whose range projections the passages pass):
natural for the compressed map. -/
theorem passCompress_natural {V L : Type} [Fintype K] [DecidableEq K] [Fintype V] [Fintype L] [DecidableEq L]
    {ιU : Matrix U K ℂ} {ιV : Matrix V L ℂ} {src : Matrix (Y × U) (U × Y) ℂ} {tgt : Matrix (Y × V) (V × Y) ℂ}
    {M : Matrix V U ℂ} (isoU : ιUᴴ * ιU = 1) (isoV : ιVᴴ * ιV = 1) (hU : MatrixPassNatural src src (ιU * ιUᴴ))
    (hV : MatrixPassNatural tgt tgt (ιV * ιVᴴ)) (h : MatrixPassNatural src tgt M) :
    MatrixPassNatural (passCompress ιU src) (passCompress ιV tgt) (ιVᴴ * M * ιU) := by
  have e := passCompress_natural_target isoV hV (passCompress_natural_source isoU hU h)
  rwa [← Matrix.mul_assoc] at e

/-- **A passage natural for a map, in entries**: `Σ_t p(y', v; t, y) A(t, u) = Σ_t A(v, t) p(y', t; u, y)`. -/
theorem passNatural_apply [Fintype K] {p : Matrix (Y × K) (K × Y) ℂ} {A : Matrix K K ℂ}
    (h : MatrixPassNatural p p A) (y' : Y) (v u : K) (y : Y) :
    ∑ t, p (y', v) (t, y) * A t u = ∑ t, A v t * p (y', t) (u, y) := by
  have hl : (p * (A ⊗ₖ (1 : Matrix Y Y ℂ))) (y', v) (u, y) = ∑ t, p (y', v) (t, y) * A t u := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  have hr : (((1 : Matrix Y Y ℂ) ⊗ₖ A) * p) (y', v) (u, y) = ∑ t, A v t * p (y', t) (u, y) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
    simp only [kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
  rw [← hl, ← hr]
  exact congrFun (congrFun h (y', v)) (u, y)

/-- **A passage passing a unit, in entries**: `Σ_u η(u) p(y', v; u, y) = [y' = y] η(v)`. -/
theorem passNatural_unit_apply [Fintype K] {p : Matrix (Y × K) (K × Y) ℂ} {η : Matrix K Unit ℂ}
    (h : MatrixPassNatural (unitCarrierPassage (H := Y)) p η) (y' : Y) (v : K) (y : Y) :
    ∑ u, η u () * p (y', v) (u, y) = if y' = y then η v () else 0 := by
  have hl : (p * (η ⊗ₖ (1 : Matrix Y Y ℂ))) (y', v) ((), y) = ∑ u, η u () * p (y', v) (u, y) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    exact Finset.sum_congr rfl fun u _ => mul_comm _ _
  have hr : (((1 : Matrix Y Y ℂ) ⊗ₖ η) * unitCarrierPassage (H := Y)) (y', v) ((), y) =
      if y' = y then η v () else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [unitCarrierPassage, Matrix.one_apply]
  rw [← hl, ← hr]
  exact congrFun (congrFun h (y', v)) ((), y)

/-- **A passage natural for a product, in entries** (the form of `ResolvedLetters.pass_mul`). -/
theorem passNatural_successive_apply [Fintype K] {p : Matrix (Y × K) (K × Y) ℂ} {m : Matrix K (K × K) ℂ}
    (h : MatrixPassNatural (successiveCablePassage p p) p m) (y' : Y) (v x : K) (y : Y) (y'' : K) :
    ∑ t, p (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, p (y₁, s) (y'', y) * p (y', t) (x, y₁) * m v (t, s) := by
  have hl : (p * (m ⊗ₖ (1 : Matrix Y Y ℂ))) (y', v) ((x, y''), y) = ∑ t, p (y', v) (t, y) * m t (x, y'') := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  have hr : (((1 : Matrix Y Y ℂ) ⊗ₖ m) * successiveCablePassage p p) (y', v) ((x, y''), y) =
      ∑ y₁, ∑ s, ∑ t, p (y₁, s) (y'', y) * p (y', t) (x, y₁) * m v (t, s) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
    simp only [kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    rw [Fintype.sum_prod_type]
    simp only [successiveCablePassage, passageBlock, Matrix.mul_apply, Finset.mul_sum]
    calc ∑ t, ∑ s, ∑ y₁, m v (t, s) * (p (y', t) (x, y₁) * p (y₁, s) (y'', y))
        = ∑ t, ∑ y₁, ∑ s, p (y₁, s) (y'', y) * p (y', t) (x, y₁) * m v (t, s) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun s _ => by ring
      _ = ∑ y₁, ∑ t, ∑ s, p (y₁, s) (y'', y) * p (y', t) (x, y₁) * m v (t, s) := Finset.sum_comm
      _ = ∑ y₁, ∑ s, ∑ t, p (y₁, s) (y'', y) * p (y', t) (x, y₁) * m v (t, s) :=
          Finset.sum_congr rfl fun y₁ _ => Finset.sum_comm
  rw [← hl, ← hr]
  exact congrFun (congrFun h (y', v)) ((x, y''), y)

end Compression

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Y : Type} [Fintype Y] [DecidableEq Y]

namespace Carrier

variable (V : F.Carrier Y)

/-- The passage of one code through a carrier is the cable over the one-letter word. -/
theorem pass_eq_cable_single (s : σ) :
    V.pass s = (V.cable [s]).submatrix (Equiv.prodCongr (Equiv.refl Y) (wordOne (fun t => (F.code t).H) s).symm)
      (Equiv.prodCongr (wordOne (fun t => (F.code t).H) s).symm (Equiv.refl Y)) := by
  rw [V.cable_single, submatrix_submatrix]
  ext ⟨y, h⟩ ⟨h', z⟩
  simp

/-- The successive cable over two words is the cable over the appended word. -/
theorem successive_cable (u v : List σ) :
    successiveCablePassage (V.cable u) (V.cable v) = (V.cable (u ++ v)).submatrix
      (Equiv.prodCongr (Equiv.refl Y) (wordAppend (fun t => (F.code t).H) u v).symm)
      (Equiv.prodCongr (wordAppend (fun t => (F.code t).H) u v).symm (Equiv.refl Y)) := by
  rw [V.cable_append, submatrix_submatrix]
  ext ⟨y, a, b⟩ ⟨⟨a', b'⟩, z⟩
  simp

/-- **The passage of a code line through a carrier** (Lemma 13.19): the passage of the code of the sort of the line,
zero between sorts; the line carrying `c` left of `y` carries `c'` right of `y'`. -/
def linePassage (y' : Y) (c' c : F.LineP) (y : Y) : ℂ :=
  if h : c'.1 = c.1 then V.pass c.1 (y', h ▸ c'.2) (c.2, y) else 0

/-- The line passage on two places of the same sort is the passage of that code. -/
theorem linePassage_mk (s : σ) (y' : Y) (h' h : (F.code s).H) (y : Y) :
    V.linePassage y' ⟨s, h'⟩ ⟨s, h⟩ y = V.pass s (y', h') (h, y) := by
  simp [linePassage]

/-- The line passage between places of different sorts is zero. -/
theorem linePassage_ne {y' : Y} {c' c : F.LineP} {y : Y} (h : c'.1 ≠ c.1) : V.linePassage y' c' c y = 0 := by
  simp [linePassage, h]

end Carrier

namespace Coords

variable (C : F.Coords)

/-- **The passage of the frame through a carrier** (Lemma 13.19): the cable of the carrier over the frame word. -/
def framePass (V : F.Carrier Y) : Matrix (Y × C.frameCode.H) (C.frameCode.H × Y) ℂ := V.cable C.frameWord

/-- **The passage of the frame passes the regular projection.** -/
theorem framePass_regular (V : F.Carrier Y) : MatrixPassNatural (C.framePass V) (C.framePass V) C.frameCode.P :=
  V.cable_natural (mat_isDiagram (F.injProj C.frameWord))

/-- **The passage of the frame passes the product of the frame code** (Lemma 13.19). -/
theorem framePass_mul (V : F.Carrier Y) :
    MatrixPassNatural (successiveCablePassage (C.framePass V) (C.framePass V)) (C.framePass V) C.frameCode.m := by
  have h := MatrixPassNatural.submatrix_source
    (V.cable_natural (mat_isDiagram (F.wordMul C.frameWord ≫ F.injProj C.frameWord)))
    (wordAppend (fun t => (F.code t).H) C.frameWord C.frameWord).symm
  rw [← V.successive_cable] at h
  exact h

/-- **The passage of the frame passes the unit of the frame code** (Lemma 13.19). -/
theorem framePass_unit (V : F.Carrier Y) :
    MatrixPassNatural (unitCarrierPassage (H := Y)) (C.framePass V) C.frameCode.η :=
  V.cable_natural (mat_isDiagram (F.wordUnit C.frameWord ≫ F.injProj C.frameWord))

/-- **The passage of the frame passes the slot exchanges** (Lemma 13.27, rule 2). -/
theorem framePass_exch (V : F.Carrier Y) (g : C.SlotPerm) :
    MatrixPassNatural (C.framePass V) (C.framePass V) (C.exchMat g) :=
  V.cable_natural (mat_isDiagram (C.slotExch g))

/-- **A slot embedding passes from the passage of its code to the passage of the frame** (Lemma 13.19). -/
theorem framePass_gmat (V : F.Carrier Y) (s : σ) (x : C.X s) :
    MatrixPassNatural (V.pass s) (C.framePass V) (C.gmat s x) := by
  have h := MatrixPassNatural.submatrix_source (V.cable_natural (mat_isDiagram (C.frameEmb s x)))
    (wordOne (fun t => (F.code t).H) s).symm
  rw [← V.pass_eq_cable_single] at h
  exact h

namespace FrameResolution

variable {C} {k : ℕ} (R : C.FrameResolution k) (V : F.Carrier Y)

/-- The image of a code line in a place of a different sort is zero. -/
theorem image_ne (c : F.LineP) (j : C.PlaceQ) (h : c.1 ≠ j.1) : R.image c j = 0 := by
  rw [image, C.slotState_eq_zero c j h]
  ext r ⟨⟩
  simp [frameStateCol, Matrix.mul_apply]

/-- The passage of the frame passes the projection onto the coordinates of the resolution. -/
theorem framePass_range : MatrixPassNatural (C.framePass V) (C.framePass V) (R.ι * R.ιᴴ) := by
  rw [R.range]
  exact C.framePass_regular V

/-- **The passage of the regular frame through a carrier** (Lemma 13.19), in the coordinates of the resolution: the
compressed cable. -/
def carrierPass : Matrix (Y × Fin k) (Fin k × Y) ℂ := passCompress R.ι (C.framePass V)

/-- The passage of the resolved frame through a carrier is unitary. -/
theorem carrierPass_unitary :
    (R.carrierPass V)ᴴ * R.carrierPass V = 1 ∧ R.carrierPass V * (R.carrierPass V)ᴴ = 1 :=
  passCompress_unitary R.iso (R.framePass_range V) (V.cable_unitary C.frameWord).1 (V.cable_unitary C.frameWord).2

/-- The passage of the frame through a carrier is natural for the frame multiplication. -/
theorem carrierPass_natural_mul :
    MatrixPassNatural (successiveCablePassage (R.carrierPass V) (R.carrierPass V)) (R.carrierPass V)
      (C.compMul R.ι) := by
  have iso2 : (R.ι ⊗ₖ R.ι)ᴴ * (R.ι ⊗ₖ R.ι) = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, R.iso, one_kronecker_one]
  have reg2 : MatrixPassNatural (successiveCablePassage (C.framePass V) (C.framePass V))
      (successiveCablePassage (C.framePass V) (C.framePass V)) ((R.ι ⊗ₖ R.ι) * (R.ι ⊗ₖ R.ι)ᴴ) := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul]
    exact MatrixPassNatural.kronecker (R.framePass_range V) (R.framePass_range V)
  have h := passCompress_natural iso2 R.iso reg2 (R.framePass_range V) (C.framePass_mul V)
  rw [passCompress_successive] at h
  exact h

/-- **The product law of the passage through a carrier** (Lemma 13.19), in the form of
`ResolvedLetters.pass_mul`. -/
theorem carrierPass_mul (y' : Y) (v x : Fin k) (y : Y) (y'' : Fin k) :
    ∑ t, R.carrierPass V (y', v) (t, y) * C.compMul R.ι t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, R.carrierPass V (y₁, s) (y'', y) * R.carrierPass V (y', t) (x, y₁) * C.compMul R.ι v (t, s) :=
  passNatural_successive_apply (R.carrierPass_natural_mul V) y' v x y y''

/-- The passage of the frame through a carrier respects the frame unit. -/
theorem carrierPass_natural_unit :
    MatrixPassNatural (unitCarrierPassage (H := Y)) (R.carrierPass V) (C.compUnit R.ι) :=
  passCompress_natural_target R.iso (R.framePass_range V) (C.framePass_unit V)

/-- **The unit law of the passage through a carrier** (Lemma 13.19). -/
theorem carrierPass_unit (y' : Y) (v : Fin k) (y : Y) :
    ∑ u, C.compUnit R.ι u () * R.carrierPass V (y', v) (u, y) = if y' = y then C.compUnit R.ι v () else 0 :=
  passNatural_unit_apply (R.carrierPass_natural_unit V) y' v y

/-- The passage of the frame through a carrier is natural for the slot permutations. -/
theorem carrierPass_natural_α (g : C.SlotPerm) : MatrixPassNatural (R.carrierPass V) (R.carrierPass V) (R.α g) :=
  passCompress_natural R.iso R.iso (R.framePass_range V) (R.framePass_range V) (C.framePass_exch V g)

/-- **Rule 2 of Lemma 13.27**: the passage through a carrier intertwines the slot action. -/
theorem carrierPass_slotAction (g : C.SlotPerm) (y' : Y) (v u : Fin k) (y : Y) :
    ∑ t, R.carrierPass V (y', v) (t, y) * R.α g t u = ∑ t, R.α g v t * R.carrierPass V (y', t) (u, y) :=
  passNatural_apply (R.carrierPass_natural_α V g) y' v u y

/-- **A merged line passes a carrier** (Lemma 13.19): moving the image `γ_j(c)` through the carrier is passing `c`
through it and merging into the same place. -/
theorem carrierPass_image (c : F.LineP) (j : C.PlaceQ) (y : Y) :
    R.carrierPass V * columnTensor (R.image c j) (basisCol y) =
      ∑ y', ∑ c', V.linePassage y' c' c y • columnTensor (basisCol y') (R.image c' j) := by
  obtain ⟨s, h⟩ := c
  obtain ⟨s', x⟩ := j
  by_cases hs : s = s'
  · subst hs
    have hP : C.framePass V * (C.frameCode.P ⊗ₖ (1 : Matrix Y Y ℂ)) =
        ((1 : Matrix Y Y ℂ) ⊗ₖ C.frameCode.P) * C.framePass V := C.framePass_regular V
    have hG : C.framePass V * (C.gmat s x ⊗ₖ (1 : Matrix Y Y ℂ)) =
        ((1 : Matrix Y Y ℂ) ⊗ₖ C.gmat s x) * V.pass s := C.framePass_gmat V s x
    have hι : ((1 : Matrix Y Y ℂ) ⊗ₖ R.ιᴴ) * ((1 : Matrix Y Y ℂ) ⊗ₖ C.frameCode.P) =
        (1 : Matrix Y Y ℂ) ⊗ₖ R.ιᴴ := by
      rw [← mul_kronecker_mul, Matrix.mul_one, R.conjTranspose_ι_mul_P]
    have hιG : ((1 : Matrix Y Y ℂ) ⊗ₖ R.ιᴴ) * ((1 : Matrix Y Y ℂ) ⊗ₖ C.gmat s x) =
        (1 : Matrix Y Y ℂ) ⊗ₖ (R.ιᴴ * C.gmat s x) := by
      rw [← mul_kronecker_mul, Matrix.mul_one]
    have hct : columnTensor (C.frameCode.P * colAt (C.gmat s x) h) (colAt (1 : Matrix Y Y ℂ) y) =
        (C.frameCode.P ⊗ₖ (1 : Matrix Y Y ℂ)) * columnTensor (colAt (C.gmat s x) h) (colAt (1 : Matrix Y Y ℂ) y) := by
      rw [kronecker_mul_columnTensor, Matrix.one_mul]
    have step : R.carrierPass V * columnTensor (R.image ⟨s, h⟩ ⟨s, x⟩) (basisCol y) =
        colAt (((1 : Matrix Y Y ℂ) ⊗ₖ (R.ιᴴ * C.gmat s x)) * V.pass s) (h, y) := by
      rw [carrierPass, passCompress, R.image_mk, basisCol_eq_colAt]
      simp only [Matrix.mul_assoc]
      rw [kronecker_mul_columnTensor, ← Matrix.mul_assoc R.ι, R.range, Matrix.one_mul, hct,
        ← Matrix.mul_assoc (C.framePass V), hP]
      simp only [← Matrix.mul_assoc]
      rw [hι, columnTensor_colAt, Matrix.mul_assoc, mul_colAt, hG, mul_colAt, ← Matrix.mul_assoc, hιG]
    first | rw [step, ← sum_smul_colAt, Fintype.sum_prod_type] | (rw [step]; dsimp only; rw [← sum_smul_colAt, Fintype.sum_prod_type])
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [sum_sigma_of_ne s]
    · refine Finset.sum_congr rfl fun h' _ => ?_
      rw [V.linePassage_mk, R.image_mk, basisCol_eq_colAt, mul_colAt, columnTensor_colAt]
    · intro c' hc'
      rw [V.linePassage_ne hc', zero_smul]
  · have hct : ∀ u : Matrix Y Unit ℂ, columnTensor (0 : Matrix (Fin k) Unit ℂ) u = 0 := fun u => by
      ext ⟨a, b⟩ ⟨⟩
      simp
    have hct' : ∀ u : Matrix Y Unit ℂ, columnTensor u (0 : Matrix (Fin k) Unit ℂ) = 0 := fun u => by
      ext ⟨a, b⟩ ⟨⟩
      simp
    rw [R.image_ne ⟨s, h⟩ ⟨s', x⟩ hs, hct, Matrix.mul_zero]
    symm
    refine Finset.sum_eq_zero fun y' _ => Finset.sum_eq_zero fun c' _ => ?_
    by_cases hc : c'.1 = s
    · rw [R.image_ne c' ⟨s', x⟩ (hc.trans_ne hs), hct', smul_zero]
    · rw [V.linePassage_ne hc, zero_smul]

/-- **The letters of the resolved frame given by a family of carriers** (Lemma 13.19): the passages of the regular frame
through the carriers, in the coordinates of the resolution. -/
def carrierLetters {letters : ℕ} {dim : Fin letters → ℕ} (Vs : ∀ a, F.Carrier (Fin (dim a))) :
    ResolvedLetters R.toSlotFrame letters dim where
  pass a := R.carrierPass (Vs a)
  unitary_left a := (R.carrierPass_unitary (Vs a)).1
  unitary_right a := (R.carrierPass_unitary (Vs a)).2
  pass_mul a := R.carrierPass_mul (Vs a)
  pass_unit a := R.carrierPass_unit (Vs a)
  pass_slotAction a g := R.carrierPass_slotAction (Vs a) (typedSlotPerm C.X (fun s => Fintype.equivFin (C.X s)) g)

end FrameResolution

end Coords

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
