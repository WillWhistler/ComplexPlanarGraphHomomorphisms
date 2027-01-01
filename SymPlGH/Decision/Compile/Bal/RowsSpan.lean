module

public import SymPlGH.Decision.Compile.Bal.RowsBlk
public import SymPlGH.Decision.Compile.Bal.RowsLeaf
public import SymPlGH.Decision.Compile.Bal.Univ.JointProof
public import SymPlGH.Decision.Compile.Bal.OrdPal.CertFacts

/-!
# The span of the listed terms at the tested words

See Section 43. For a certificate in row form passing the block checks
(`blkOK`), every map `f` of `H` between the word `T_a` of a leaf and the tested word `X` decodes into the
span of the decoded test values (`RowsHS`): `f = Σ_{j,k} p_j^† (p_j f q_k^†)... ` over the blocks `p_j` of
`E_{T_a}` and `q_k` of `E_X` (`mem_of_blocks`), every middle factor lies in `H` between normal words and
hence in the span of the listed terms (the queries of the tested spaces are listed with their universal
diagram lists, `spansH_of_queries`), and the block identities turn `M_ℓ (q_k^† g p_j) M_{r_a}` into the
decoded test value `M_{ℓ+1+k} g M_{r_a+1+j}` (`rowsHS_of_blk`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.RowsRd

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile SymPlGH.Decision.Diagram RowsTok RowsEnc

/-! ### Sums of composites -/

section Lists

variable {C : Type*} [Category C] [Preadditive C]

/-- Composition distributes over a list sum on the left factor. -/
theorem list_sum_comp {ι : Type*} {X Y Z : C} (l : List ι) (g : ι → (X ⟶ Y)) (h : Y ⟶ Z) :
    (l.map g).sum ≫ h = (l.map fun i => g i ≫ h).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Preadditive.add_comp, ih]

/-- Composition distributes over a list sum on the right factor. -/
theorem comp_list_sum {ι : Type*} {X Y Z : C} (h : X ⟶ Y) (l : List ι) (g : ι → (Y ⟶ Z)) :
    h ≫ (l.map g).sum = (l.map fun i => h ≫ g i).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Preadditive.comp_add, ih]

end Lists

/-- Every member of the first list of a pointwise relation is related to an indexed member of the
    second. -/
theorem exists_zipIdx {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β} (h : List.Forall₂ R l₁ l₂)
    {a : α} (ha : a ∈ l₁) : ∃ b j, (b, j) ∈ l₂.zipIdx ∧ R a b := by
  obtain ⟨b, hb, hr⟩ := exists_of_forall₂ h a ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  exact ⟨_, j, List.mem_zipIdx_iff_getElem?.2 (by simp [hj]), hr⟩

/-- A chain of flat products can be regrouped. -/
theorem fmul_chain (a x nq np t : ℕ) (Lm Qa G Pm R : FM) :
    fmul a x 1 Lm (fmul x t 1 (fmul x np t (fmul x nq np Qa G) Pm) R) =
      fmul a nq 1 (fmul a x nq Lm Qa) (fmul nq np 1 G (fmul np t 1 Pm R)) := by
  rw [fmul_assoc x np t 1, fmul_assoc x nq np 1, ← fmul_assoc a x nq 1]

section Model

variable {s : Shape} {A : ℕ → FM} {M : Model s A} {Dt : M.WData}

local notation "ev" => Ev (s.mat A) s.rows s.cols
local notation "Gw" => real (gl M.R M.D)

/-- The decoded value `M_ℓ · read f · M_r` of a map, as a linear map. -/
def sandwich (a b c d : ℕ) (Lm Rm : FM) (X Y : M.C) : (X ⟶ Y) →ₗ[ℂ] FM where
  toFun g := fmul a b c Lm (fmul b d c (M.r.read g) Rm)
  map_add' f g := by simp only [map_add, fmul_add_left, fmul_add_right]
  map_smul' z f := by simp only [map_smul, fmul_smul_left, fmul_smul_right, RingHom.id_apply]

/-- **A map is decoded into a submodule** when all its block components are: `f = Σ_{p,q} p (p^† f q) q^†`
over isometric lists of blocks of its source and target. -/
theorem mem_of_blocks {X Y : M.C} {P : List (Block M.R M.D X)} {Q : List (Block M.R M.D Y)}
    (hP : IsIsometryList M.d P) (hQ : IsIsometryList M.d Q) (Φ : (X ⟶ Y) →ₗ[ℂ] FM) (S : Submodule ℂ FM)
    (f : X ⟶ Y) (h : ∀ p ∈ P, ∀ q ∈ Q, Φ (p.2.2 ≫ (M.d.adjoint p.2.2 ≫ f ≫ q.2.2) ≫ M.d.adjoint q.2.2) ∈ S) :
    Φ f ∈ S := by
  have e : f = (P.map fun p => (Q.map fun q =>
      p.2.2 ≫ (M.d.adjoint p.2.2 ≫ f ≫ q.2.2) ≫ M.d.adjoint q.2.2).sum).sum := by
    calc f = (P.map fun p => p.2.2 ≫ M.d.adjoint p.2.2).sum ≫ f ≫
          (Q.map fun q => q.2.2 ≫ M.d.adjoint q.2.2).sum := by
          rw [show (P.map fun p => p.2.2 ≫ M.d.adjoint p.2.2).sum = 𝟙 X from hP,
            show (Q.map fun q => q.2.2 ≫ M.d.adjoint q.2.2).sum = 𝟙 Y from hQ, Category.id_comp, Category.comp_id]
      _ = _ := by
          rw [list_sum_comp]
          congr 1
          refine List.map_congr_left fun p _ => ?_
          rw [comp_list_sum, comp_list_sum]
          congr 1
          refine List.map_congr_left fun q _ => ?_
          simp only [Category.assoc]
  rw [e, map_list_sum, List.map_map]
  refine Spaces.Words.list_sum_mem S _ _ fun p hp => ?_
  first | rw [Function.comp, map_list_sum, List.map_map] | (rw [Function.comp]; dsimp only; rw [map_list_sum, List.map_map])
  exact Spaces.Words.list_sum_mem S _ _ fun q hq => h p hp q hq

/-! ### The tested spaces are spanned -/

/-- A found query has the given normal forms. -/
theorem qHas_spec {u v : List ℕ} (h : qHas s u v = true) :
    ∃ e ∈ s.queries, Prog.nrm s e.1 = Prog.nrm s u ∧ Prog.nrm s e.2.1 = v := by
  simp only [qHas, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

/-- At a listed query, the listed terms span the maps between its two words. -/
theorem spanAt_of_query (hD : Dt.Matches) (hS : M.SlotsRead) (hok : s.SymShapeOK) (hJ : M.JointFibres Dt)
    (hu : s.univB = true) {e : List ℕ × List ℕ × List (List ℕ)} (he : e ∈ s.queries) {U V : Word s.Sym}
    (hU : s.canonS e.1 = U) (hV : s.canonS e.2.1 = V) : M.SpanAt Dt U V := by
  intro σ hσ
  have key := M.sym_le_span_lvals hD hS hok hJ he (Shape.prefixOK_of_univB hu hok he)
  rw [hU, hV] at key
  exact key σ hσ

/-- **The queries of a tested space give its spanning** (Lemma 43.1 at the listed queries). -/
theorem spansH_of_queries (hD : Dt.Matches) (hS : M.SlotsRead) (hok : s.SymShapeOK) (hJ : M.JointFibres Dt)
    (hu : s.univB = true) {w : (ℕ × List ℕ) × (ℕ × List ℕ)} (hw : queriesPresent s w = true) :
    M.SpansH Dt (s.odec w.1.1) (s.canonS w.1.2) (s.odec w.2.1) (s.canonS w.2.2) := by
  have hoc : ∀ k, ocN s k = s.ocode (s.odec k) := fun k => (Prog.ocode_odec' s k).symm
  simp only [queriesPresent, Bool.and_eq_true, List.all_eq_true] at hw
  obtain ⟨hb, hr⟩ := hw
  refine ⟨fun b hbm h1 h2 => ?_, fun hij => ?_⟩
  · have hbq := hb b hbm
    rw [hoc, hoc, ← h1, ← h2] at hbq
    simp only [decide_true, Bool.and_self, Bool.not_true, Bool.false_or] at hbq
    obtain ⟨e, he, h3, h4⟩ := qHas_spec hbq
    refine spanAt_of_query hD hS hok hJ hu he ?_ ?_
    · rw [← Prog.canonS_nrm s e.1, h3, Prog.canonS_nrm]
    · rw [← Prog.canonS_nrm s e.2.1, h4, Prog.canonS_cat]
  · have hc : ocN s w.1.1 = ocN s w.2.1 := by rw [hoc, hoc, hij]
    rw [hc] at hr
    simp only [decide_true, Bool.not_true, Bool.false_or] at hr
    obtain ⟨e, he, h3, h4⟩ := qHas_spec hr
    refine spanAt_of_query hD hS hok hJ hu he ?_ ?_
    · rw [← Prog.canonS_nrm s e.1, h3, Prog.canonS_nrm]
    · rw [← Prog.canonS_nrm s e.2.1, h4, Shape.canonS_unit]

/-! ### The blocks on data read the encoding -/

/-- **The encoding blocks on data read the encoding** `E_X` of a right-nested word. -/
theorem encodings_rd {bas : List ℕ} (hk : 0 < s.kdim) (hb : BasisOK (s := s) (A := A) bas) (hA : ActAll s)
    (hns : s.nsym ≤ s.dims.length) (hD : Dt.Matches) (hS : M.SlotsRead) (cs : List ℕ) :
    List.Forall₂ (fun (p : Block M.R M.D (Gw (s.canonG cs))) (b : BlkD) =>
      p.1 = s.odec b.1 ∧ p.2.1 = s.canonS b.2.1 ∧ RdEv M b.2.2 p.2.2)
      (encodings Dt.P Dt.E (s.canonG cs)) (encBlocks s bas cs) := by
  have h := encsT_rd (M := M) hk hb hA hns hD hS (s.canonG cs)
  rw [← encBlocks_dec, List.forall₂_map_right_iff] at h
  exact h

/-! ### The span of the listed terms at the tested words -/

/-- **The row form of the decoded span at the blocks** (for Theorem 43.4): at a layout passing the block checks and
literal basis columns, for data read from the shape passing the listed checks, every map of `H` between the
word of a leaf and the tested word decodes into the span of any set containing the decoded values
`M_{ℓ+1+k} h M_{r_a+1+j}` of the listed terms `h` at the tests. -/
theorem rowsHS_of_blk (hD : Dt.Matches) (hck : M.ListedChecksAt Dt) (hEx : s.Extra A)
    (hAc : s.ActionChecks A) (hSym : s.SymChecks A) {L : List ℝ} (hL : s.Lits L A) {lay : RowsLayout}
    (hbas : basisOK s.view lay = true) (hblk : blkOK s lay = true)
    (pairs : List ((ℕ × ℕ) × (ℕ × ℕ))) (S : Set FM)
    (hT : ∀ t ∈ testsAtFn s lay pairs, ∀ h ∈ M.hterms (s.odec t.1.1.1) (s.odec t.1.2.1) (s.canonS t.1.1.2)
      (s.canonS t.1.2.2),
      fmul (s.rows t.2.1.2) (s.csz (s.rl (s.odec t.1.2.1) ++ s.sl (s.canonS t.1.2.2))) (s.cols t.2.1.1)
        (s.mat A t.2.1.2) (fmul (s.csz (s.rl (s.odec t.1.2.1) ++ s.sl (s.canonS t.1.2.2)))
          (s.csz (s.rl (s.odec t.1.1.1) ++ s.sl (s.canonS t.1.1.2))) (s.cols t.2.1.1) (M.r.read h)
          (s.mat A t.2.1.1)) ∈ S) :
    RowsCert.RowsHS M Dt lay S := by
  simp only [blkOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hblk
  obtain ⟨⟨⟨⟨⟨hu, hokb⟩, hk⟩, hns⟩, hreq⟩, hqp⟩ := hblk
  have hok : s.SymShapeOK := (Shape.symOKb_iff s).1 hokb
  have hJ := Model.jointFibres M hD hck hAc hSym hok
  have hS := hck.slots
  have hX : ∀ e, e ∈ blkReq s lay ++ sizeReq s lay → e ∈ s.extra := fun e he => by
    have h := hreq e he
    simp only [memE, List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨e', he', rfl⟩ := h
    exact he'
  have hA : ActAll s := by
    intro c hc i hi
    have hm : ∀ e ∈ actIds s c, e ∈ s.extra := fun e he => hX e (List.mem_append_right _
      (List.mem_append_right _ (List.mem_flatMap.2 ⟨c, List.mem_range.2 (by omega), he⟩)))
    have h1 := OrdPal.sizeId_sizes hEx (hm _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩))
    have h2 := OrdPal.sizeId_sizes hEx (hm _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi,
      List.mem_cons_of_mem _ List.mem_cons_self⟩))
    exact ⟨h1.1, h1.2, h2.1, h2.2⟩
  have hb : BasisOK (s := s) (A := A) lay.1.2.2.2.1 :=
    OrdPal.basis_ucol hbas hL fun i hi => OrdPal.sizeId_sizes hEx (hX _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))))
  intro y hy f hf
  have hPR := encodings_rd (M := M) (Dt := Dt) hk hb hA hns hD hS y.2.2
  have hQR := encodings_rd (M := M) (Dt := Dt) hk hb hA hns hD hS lay.2.2.1
  have eT : M.r.osz (Gw (s.canonG y.2.2)) = s.csz (s.gl' (s.canonG y.2.2)) := by
    show szL M.r.dim (M.r.ol _) = _; rw [M.ol_greal, csz_eq M _ (Shape.inner_gl _)]
  have eX : M.r.osz (Gw (s.canonG lay.2.2.1)) = s.csz (s.gl' (s.canonG lay.2.2.1)) := by
    show szL M.r.dim (M.r.ol _) = _; rw [M.ol_greal, csz_eq M _ (Shape.inner_gl _)]
  have eN : ∀ (k : ℕ) (u : List ℕ), M.r.osz (normal M.R M.D (s.odec k) (s.canonS u)) =
      s.csz (s.rl (s.odec k) ++ s.sl (s.canonS u)) := fun k u => by
    show szL M.r.dim (M.r.ol _) = _
    rw [M.ol_normal, csz_eq M _ (Shape.inner_append.2 ⟨Shape.inner_rl _, Shape.inner_sl _⟩)]
  have hrs := OrdPal.sizeId_sizes hEx (hX _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_flatMap.2 ⟨y, hy, List.mem_cons_self⟩))))
  have hlc := OrdPal.colId_cols hEx (hX _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)))
  have hr : ev [(0, y.2.1, 0)] (M.r.osz (Gw (s.canonG y.2.2)), 1, s.mat A y.2.1) :=
    ev_sizes (ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols) y.2.1 0) (hrs.1.trans eT.symm) hrs.2
  have hl : ev [(0, lay.1.2.1, 0)] (s.rows lay.1.2.1, M.r.osz (Gw (s.canonG lay.2.2.1)), s.mat A lay.1.2.1) :=
    ev_sizes (ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols) lay.1.2.1 0) rfl (hlc.trans eX.symm)
  show sandwich (s.rows lay.1.2.1) (M.r.osz (Gw (s.canonG lay.2.2.1))) 1 (M.r.osz (Gw (s.canonG y.2.2)))
    (s.mat A lay.1.2.1) (s.mat A y.2.1) _ _ f ∈ Submodule.span ℂ S
  refine mem_of_blocks (encodings_isometry hck.unitary hck.isometric _)
    (encodings_isometry hck.unitary hck.isometric _) _ _ f fun p hp q hq => ?_
  obtain ⟨bp, j, hbpj, hRp⟩ := exists_zipIdx hPR hp
  obtain ⟨bq, k, hbqk, hRq⟩ := exists_zipIdx hQR hq
  obtain ⟨i, U, pm⟩ := p
  obtain ⟨i', V, qm⟩ := q
  obtain ⟨rfl, rfl, hpm⟩ := hRp
  obtain ⟨rfl, rfl, hqm⟩ := hRq
  have hg := hf ⟨_, _, pm⟩ hp ⟨_, _, qm⟩ hq
  -- the tested space is spanned
  have ht0 : (((bp.1, bp.2.1), (bq.1, bq.2.1)), (y.2.1 + 1 + j, lay.1.2.1 + 1 + k),
      ((1, 1), ([] : List ((ℕ × ℕ) × (ℕ × ℕ))))) ∈ testsAtFn s lay [] :=
    List.mem_flatMap.2 ⟨y, hy, List.mem_flatMap.2 ⟨(bp, j), hbpj, List.mem_map.2 ⟨(bq, k), hbqk, rfl⟩⟩⟩
  have hlm : M.LMem _ _ _ _ (M.d.adjoint pm ≫ f ≫ qm) :=
    Model.lmem_of_mem hS hD (spansH_of_queries hD hS hok hJ hu (hqp _ ht0)) hg
  -- the block identities
  have hρ := hX _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨y, hy,
    List.mem_cons_of_mem _ (List.mem_map.2 ⟨(bp, j), hbpj, rfl⟩)⟩)))
  have hla := hX _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _
    (List.mem_map.2 ⟨(bq, k), hbqk, rfl⟩))))
  have E1 := extra_of_ev hEx hρ (ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols) _ 0) (ev_mul hpm hr 0 0)
  have E2 := extra_of_ev hEx hla (ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols) _ 0)
    (ev_mul hl (rd_adj hqm) 0 0)
  simp only at E1 E2
  have mρ : s.mat A (y.2.1 + 1 + j) = fmul (M.r.osz (normal M.R M.D (s.odec bp.1) (s.canonS bp.2.1)))
      (M.r.osz (Gw (s.canonG y.2.2))) 1 (M.r.read pm) (s.mat A y.2.1) := by
    rw [← fbox_of_boxed (boxed_mat (s := s) (A := A) (y.2.1 + 1 + j)), E1.2.2, E1.1, E1.2.1,
      fbox_of_boxed (boxed_fmul _ _ _ _ _)]
  have mla : s.mat A (lay.1.2.1 + 1 + k) = fmul (s.rows lay.1.2.1) (M.r.osz (Gw (s.canonG lay.2.2.1)))
      (M.r.osz (normal M.R M.D (s.odec bq.1) (s.canonS bq.2.1))) (s.mat A lay.1.2.1) (M.r.read (M.d.adjoint qm)) := by
    rw [← fbox_of_boxed (boxed_mat (s := s) (A := A) (lay.1.2.1 + 1 + k)), E2.2.2, E2.1, E2.2.1,
      fbox_of_boxed (boxed_fmul _ _ _ _ _)]
  -- the decoded value of the block component is a decoded test value
  have key : sandwich (s.rows lay.1.2.1) (M.r.osz (Gw (s.canonG lay.2.2.1))) 1 (M.r.osz (Gw (s.canonG y.2.2)))
      (s.mat A lay.1.2.1) (s.mat A y.2.1) _ _ (pm ≫ (M.d.adjoint pm ≫ f ≫ qm) ≫ M.d.adjoint qm) =
      sandwich (s.rows (lay.1.2.1 + 1 + k)) (s.csz (s.rl (s.odec bq.1) ++ s.sl (s.canonS bq.2.1)))
        (s.cols (y.2.1 + 1 + j)) (s.csz (s.rl (s.odec bp.1) ++ s.sl (s.canonS bp.2.1)))
        (s.mat A (lay.1.2.1 + 1 + k)) (s.mat A (y.2.1 + 1 + j)) _ _ (M.d.adjoint pm ≫ f ≫ qm) := by
    simp only [sandwich, LinearMap.coe_mk, AddHom.coe_mk]
    rw [M.r.read_comp, M.r.read_comp, mρ, mla, E1.2.1, E2.1, ← eN, ← eN]
    exact fmul_chain _ _ _ _ _ _ _ _ _ _
  rw [key]
  have hm := Submodule.mem_map_of_mem (f := sandwich (s.rows (lay.1.2.1 + 1 + k))
    (s.csz (s.rl (s.odec bq.1) ++ s.sl (s.canonS bq.2.1))) (s.cols (y.2.1 + 1 + j))
    (s.csz (s.rl (s.odec bp.1) ++ s.sl (s.canonS bp.2.1))) (s.mat A (lay.1.2.1 + 1 + k)) (s.mat A (y.2.1 + 1 + j))
    _ _) hlm
  rw [Submodule.map_span] at hm
  refine Submodule.span_mono ?_ hm
  rintro _ ⟨h, hh, rfl⟩
  exact hT _ (List.mem_flatMap.2 ⟨y, hy, List.mem_flatMap.2 ⟨(bp, j), hbpj, List.mem_map.2 ⟨(bq, k), hbqk, rfl⟩⟩⟩)
    h hh

end Model

/-! ### Block counts -/

section Counts

variable (s : Shape) (bas : List ℕ)

/-- Every list of a list of lists is at most as long as the flattened list. -/
theorem length_getD_le_flatten {α : Type} (L : List (List α)) (n : ℕ) : (L.getD n []).length ≤ L.flatten.length := by
  rw [List.length_flatten]
  rcases hn : L[n]? with _ | r
  · simp [List.getD_eq_getElem?_getD, hn]
  · rw [List.getD_eq_getElem?_getD, hn, Option.getD_some]
    exact List.le_sum_of_mem (List.mem_map_of_mem (List.mem_of_getElem? hn))

/-- A member of a list of lists of lists flattens to at most the length of the doubly flattened
    list. -/
theorem length_flatten_le {α : Type} : ∀ (L : List (List (List α))) (r : List (List α)), r ∈ L →
    r.flatten.length ≤ L.flatten.flatten.length
  | [], _, h => absurd h List.not_mem_nil
  | r' :: L, r, h => by
    rw [List.flatten_cons, List.flatten_append, List.length_append]
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_add_right _ _
    · exact (length_flatten_le L r h).trans (Nat.le_add_left _ _)

/-- Every list of encoding blocks is at most as long as the list of all blocks. -/
theorem eblk_length_le (i l : ℕ) : (s.eblk i l).length ≤ s.eall.length := by
  unfold Shape.eblk Shape.eall
  refine (length_getD_le_flatten _ l).trans ?_
  rcases hn : s.eblocks[i]? with _ | r
  · simp [List.getD_eq_getElem?_getD, hn]
  · rw [List.getD_eq_getElem?_getD, hn, Option.getD_some]
    exact length_flatten_le _ r (List.mem_of_getElem? hn)

/-- If each `f x` for `x ∈ l` has length at most `B`, then `l.flatMap f` has length at most
    `l.length * B`. -/
theorem length_flatMap_le {α β : Type} {l : List α} {f : α → List β} {B : ℕ} (h : ∀ x ∈ l, (f x).length ≤ B) :
    (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have := h x List.mem_cons_self
    omega

/-- **The transitions of one letter have at most `|eall| + 1` blocks.** -/
theorem blkLeaf_length_le (c k : ℕ) (u : List ℕ) : (blkLeaf s bas c k u).length ≤ s.eall.length + 1 := by
  unfold blkLeaf
  split_ifs
  · simp
  · simp
  · rw [List.length_map]; exact (eblk_length_le s _ _).trans (Nat.le_succ _)
  · simp

/-- The forward pass of the encoding blocks has at most `|ts| (|eall| + 1)^|l|` entries. -/
theorem blkPass_length_le : ∀ (l : List ℕ) (ts : List BlkD),
    (blkPass s bas l ts).length ≤ ts.length * (s.eall.length + 1) ^ l.length
  | [], ts => by simp [blkPass]
  | [c], ts => by
    rw [blkPass, List.length_singleton, pow_one]
    exact length_flatMap_le fun t _ => by rw [blkFinal, List.length_map]; exact blkLeaf_length_le s bas _ _ _
  | c :: d :: l, ts => by
    rw [blkPass]
    refine (blkPass_length_le (d :: l) _).trans ?_
    have h := length_flatMap_le (l := ts) (f := blkStep s bas c (d :: l)) (B := s.eall.length + 1)
      fun t _ => by rw [blkStep, List.length_map]; exact blkLeaf_length_le s bas _ _ _
    calc (ts.flatMap (blkStep s bas c (d :: l))).length * (s.eall.length + 1) ^ (d :: l).length
        ≤ ts.length * (s.eall.length + 1) * (s.eall.length + 1) ^ (d :: l).length := Nat.mul_le_mul_right _ h
      _ = ts.length * (s.eall.length + 1) ^ (c :: d :: l).length := by
        rw [List.length_cons (a := c), pow_succ]; ring

/-- **The number of blocks of the encoding `E_X`** of a word of `n` letters is at most `(|eall| + 1)^n`,
with `eall` the entries of the supplied decompositions. -/
theorem encBlocks_length_le (cs : List ℕ) : (encBlocks s bas cs).length ≤ (s.eall.length + 1) ^ cs.length := by
  rw [encBlocks, List.length_map]
  simpa using blkPass_length_le s bas cs [(0, [0], [])]

end Counts

end SymPlGH.Decision.Compile.Bal.RowsRd
