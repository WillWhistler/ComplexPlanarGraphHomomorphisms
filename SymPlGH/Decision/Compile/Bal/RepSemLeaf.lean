module

public import SymPlGH.Decision.Compile.Bal.CornerRdCalc
public import SymPlGH.Decision.Compile.Bal.RowsSpan

/-!
# The linear tests of a row table at the readings of a realized category

Section 43 (for a pair `X, Y` the returned `H` are all
`(η'^*/‖η'‖² ⊗ 1_Y) A (η' ⊗ 1_X)`) and Lemma 43.2 (the blocks of the transitions). For a leaf
`(u_a, r_a, T_a)` of the row table of a certificate in row form, the tests of `testsAtFn` are indexed by the
blocks `p_j` of the transition `E_{T_a}` and the blocks `q_k` of the transition `E_X` of the tested word. The
block identities of the layout (`blkReq`) make the test slots `r_a + 1 + j` and `ℓ + 1 + k` the products
`p_j r_a` and `M_ℓ q_k^†`, and the encoding blocks are readings of maps of the realized category (`TokRd`). So
the decoded test value at the reading `M` of a map between the normal words of the blocks is the decoded value
`M_ℓ · M' · M_{r_a}` (`leafDec`) of the reading `M' = q_k^† M p_j` of a map from the word of the leaf to the
tested word (`cornerRd_comp`, `cornerRd_adjoint`), and the linear tests at the readings follow from the tests
on the decoded values of the maps of the realized category from the words of the leaves to the tested word
(`repSem_of_leafDec`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

universe u v

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Compile RowsTok

/-- **The decoded value at the tested word** of a flat matrix from the word of a leaf `y = (u_a, r_a, T_a)`:
`M_ℓ · M · M_{r_a}`, with the decoding slot `ℓ` of the layout and the decoded input slot `r_a` of the leaf. -/
def leafDec (s : Shape) (A : ℕ → FM) (lay : RowsLayout) (y : ℕ × ℕ × List ℕ) (M : FM) : FM :=
  fmul (s.rows lay.1.2.1) (s.csz (s.gl' (s.canonG lay.2.2.1))) 1 (s.mat A lay.1.2.1)
    (fmul (s.csz (s.gl' (s.canonG lay.2.2.1))) (s.csz (s.gl' (s.canonG y.2.2))) 1 M (s.mat A y.2.1))

section Corner

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
  {κ : Type} [Fintype κ] (R : κ → C) (D : Bool → C) {z : C} (hz : 𝟙 z = 0)

/-- **The linear tests of a row table at the readings of a realized category** (Section 43 and
Lemma 43.2): if, for every leaf, the decoded values `M_ℓ · M · M_{r_a}` of the readings of the maps from the
word of the leaf to the tested word agree at the coordinate pairs, the linear tests hold at the readings. -/
theorem repSem_of_leafDec {s : Shape} {A : ℕ → FM} {lay : RowsLayout}
    {pairs : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (hblk : ∀ e ∈ blkReq s lay, e ∈ s.extra) (hExtra : s.Extra A)
    (hdims : s.dims = bimDims G R D z) (hk : s.kdim = F.k)
    (henc : ∀ cs ∈ lay.2.2.1 :: lay.2.1.map (·.2.2), ∀ p ∈ encBlocks s lay.1.2.2.2.1 cs,
      TokRd G R D hz s A p.2.2 (s.gl' (s.canonG cs)) (blkNl s p.1 p.2.1))
    (hdec : ∀ y ∈ lay.2.1, ∀ M, CornerRd G R D hz (s.gl' (s.canonG y.2.2)) (s.gl' (s.canonG lay.2.2.1)) M →
      ∀ w ∈ pairs, leafDec s A lay y M w.1.1 w.1.2 = leafDec s A lay y M w.2.1 w.2.2) :
    RepSem G R D hz s A (testsAtFn s lay pairs) := by
  intro t ht M hM w hw
  rw [s.decodeF_one A (testsAtFn_one ht)]
  simp only [testsAtFn, List.mem_flatMap, List.mem_map] at ht
  obtain ⟨y, hy, ⟨bp, j⟩, hbpj, ⟨bq, k⟩, hbqk, rfl⟩ := ht
  dsimp only at hbpj hM hw ⊢
  -- the sizes of the decoded input slot and of the decoding slot
  have hrs : s.rows y.2.1 = s.csz (s.gl' (s.canonG y.2.2)) ∧ s.cols y.2.1 = 1 :=
    OrdPal.sizeId_sizes hExtra (hblk _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, hy, List.mem_cons_self⟩)))
  have hlc := OrdPal.colId_cols hExtra (hblk _ (List.mem_append_right _ List.mem_cons_self))
  -- the block tokens read maps of the realized category
  obtain ⟨P, hPev, hPrd⟩ := henc y.2.2 (List.mem_cons_of_mem _ (List.mem_map.2 ⟨y, hy, rfl⟩)) bp
    (List.fst_mem_of_mem_zipIdx hbpj)
  obtain ⟨Q, hQev, hQrd⟩ := henc lay.2.2.1 List.mem_cons_self bq (List.fst_mem_of_mem_zipIdx hbqk)
  -- the block identities
  have hρ := hblk _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, hy,
    List.mem_cons_of_mem _ (List.mem_map.2 ⟨(bp, j), hbpj, rfl⟩)⟩))
  have hla := hblk _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨(bq, k), hbqk, rfl⟩)))
  have hr : Ev (s.mat A) s.rows s.cols [(0, y.2.1, 0)] (s.csz (s.gl' (s.canonG y.2.2)), 1, s.mat A y.2.1) :=
    ev_sizes (ev_mat y.2.1 0) hrs.1 hrs.2
  have hl : Ev (s.mat A) s.rows s.cols [(0, lay.1.2.1, 0)]
      (s.rows lay.1.2.1, s.csz (s.gl' (s.canonG lay.2.2.1)), s.mat A lay.1.2.1) :=
    ev_sizes (ev_mat lay.1.2.1 0) rfl hlc
  have E1 := extra_of_ev hExtra hρ (ev_mat _ 0) (ev_mul hPev hr 0 0)
  have E2 := extra_of_ev hExtra hla (ev_mat _ 0) (ev_mul hl (ev_adj hQev 0 0) 0 0)
  simp only at E1 E2
  have mρ : s.mat A (y.2.1 + 1 + j) = fmul (s.csz (blkNl s bp.1 bp.2.1)) (s.csz (s.gl' (s.canonG y.2.2)))
      1 P (s.mat A y.2.1) := by
    have hb : Boxed (s.rows (y.2.1 + 1 + j)) (s.cols (y.2.1 + 1 + j)) (s.mat A (y.2.1 + 1 + j)) :=
      boxed_fbox _ _ _
    rw [← fbox_of_boxed hb, E1.2.2, E1.1, E1.2.1, fbox_of_boxed (boxed_fmul _ _ _ _ _)]
  have mla : s.mat A (lay.1.2.1 + 1 + k) = fmul (s.rows lay.1.2.1) (s.csz (s.gl' (s.canonG lay.2.2.1)))
      (s.csz (blkNl s bq.1 bq.2.1)) (s.mat A lay.1.2.1)
      (fadj (s.csz (blkNl s bq.1 bq.2.1)) (s.csz (s.gl' (s.canonG lay.2.2.1))) Q) := by
    have hb : Boxed (s.rows (lay.1.2.1 + 1 + k)) (s.cols (lay.1.2.1 + 1 + k)) (s.mat A (lay.1.2.1 + 1 + k)) :=
      boxed_fbox _ _ _
    rw [← fbox_of_boxed hb, E2.2.2, E2.1, E2.2.1, fbox_of_boxed (boxed_fmul _ _ _ _ _)]
  -- the decoded test value is the decoded value of a map from the word of the leaf to the tested word
  have hcs := csz_eq_bimSz G R D hz hdims hk
  have hstate : CornerRd G R D hz (s.gl' (s.canonG y.2.2)) (s.gl' (s.canonG lay.2.2.1))
      (fmul (s.csz (s.gl' (s.canonG lay.2.2.1))) (s.csz (blkNl s bp.1 bp.2.1)) (s.csz (s.gl' (s.canonG y.2.2)))
        (fmul (s.csz (s.gl' (s.canonG lay.2.2.1))) (s.csz (blkNl s bq.1 bq.2.1)) (s.csz (blkNl s bp.1 bp.2.1))
          (fadj (s.csz (blkNl s bq.1 bq.2.1)) (s.csz (s.gl' (s.canonG lay.2.2.1))) Q) M) P) := by
    have h1 := cornerRd_adjoint G R D hz hQrd
    have h2 := cornerRd_comp G R D hz hM h1
    have h3 := cornerRd_comp G R D hz hPrd h2
    simp only [hcs] at h3 ⊢
    exact h3
  have key := hdec y hy _ hstate w hw
  simp only [leafDec] at key
  have e : ∀ a b : ℕ, fmul (s.rows (lay.1.2.1 + 1 + k)) (s.csz (s.rl (s.odec bq.1) ++ s.sl (s.canonS bq.2.1)))
      (s.cols (y.2.1 + 1 + j)) (s.mat A (lay.1.2.1 + 1 + k))
      (fmul (s.csz (s.rl (s.odec bq.1) ++ s.sl (s.canonS bq.2.1)))
        (s.csz (s.rl (s.odec bp.1) ++ s.sl (s.canonS bp.2.1))) (s.cols (y.2.1 + 1 + j)) M
        (s.mat A (y.2.1 + 1 + j))) a b =
      fmul (s.rows lay.1.2.1) (s.csz (s.gl' (s.canonG lay.2.2.1))) 1 (s.mat A lay.1.2.1)
        (fmul (s.csz (s.gl' (s.canonG lay.2.2.1))) (s.csz (s.gl' (s.canonG y.2.2))) 1
          (fmul (s.csz (s.gl' (s.canonG lay.2.2.1))) (s.csz (blkNl s bp.1 bp.2.1)) (s.csz (s.gl' (s.canonG y.2.2)))
            (fmul (s.csz (s.gl' (s.canonG lay.2.2.1))) (s.csz (blkNl s bq.1 bq.2.1)) (s.csz (blkNl s bp.1 bp.2.1))
              (fadj (s.csz (blkNl s bq.1 bq.2.1)) (s.csz (s.gl' (s.canonG lay.2.2.1))) Q) M) P)
          (s.mat A y.2.1)) a b := by
    intro a b
    rw [mla, mρ, E2.1, E1.2.1]
    exact congrFun (congrFun (RowsRd.fmul_chain _ _ _ _ _ _ _ _ _ _).symm a) b
  exact (e _ _).trans (key.trans (e _ _).symm)

end Corner

end SymPlGH.Decision.Compile.Bal
