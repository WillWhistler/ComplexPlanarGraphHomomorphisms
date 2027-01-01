module

public import SymPlGH.Decision.Even.Exist.CertFrameAssembly
public import SymPlGH.Decision.Even.Exist.CompletedBasis

/-!
# The terms of the completion generators of a frame

Section 42 (the expansion is bent to a state on `Y = Z_i X Z_k^∨`. This state is required to equal
`∑_ν J_ν(ω_{B_ν} ⊗ ω_{A_ν})`, and both naturality equations and the allowedness of each `J_ν` are checked), and
Lemma 14.20 applies separately to these paid states (Theorem 42.2), at the frame of the certificate.

The reading `Γ_e` of a completion generator reads only the decompositions, the dimensions, the paths, the generator's
name, letter and block, and the block slots (`gammaMat_congr₂`). The slots of a frame are listed with the slots of
the completion generators after all the others (`preNames`), so a frame with other terms of its generators
(`withTerms`) has the same positions of these slots (`pos_withTerms`) and the same readings (`gammaMat_withTerms`). At
a frame whose block slots hold the blocks of a block system (`laid_blk`) the expansion of every generator
(`BlockSys.exists_genExpansionB`) gives the terms: at least one and at most the dimension of the word of the generator,
each an actual completed coupon natural for both strands, and with these terms the values of the generators are the
readings `Γ_e` (`exists_genTerms`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert SymPlGH.Decision.Run
open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Decision.Branch SymPlGH.NativeOwner
open SymPlGH.Even.Support SymPlGH.Even.Support.NativeObject
open scoped BigOperators

/-! ### The readings of the generators on two shapes -/

section Congr

variable {s₁ s₂ : Shape} {R₁ R₂ : EvenRoles} {Q₁ Q₂ : PRoles}

/-- The matrix walk along a path agrees for two shapes, roles and matrices that agree on the data
    it reads. -/
theorem vMat_congr₂ {mat₁ mat₂ : ℕ → FM} (heb : ∀ c l, s₁.eblk c l = s₂.eblk c l)
    (hdim : ∀ c, dimC s₁ c = dimC s₂ c) (hR : ∀ x, R₁.dim x = R₂.dim x) (hQ : ∀ a, Q₁.rem a = Q₂.rem a)
    (h0 : mat₁ 0 = mat₂ 0) (hm : ∀ c l, ∀ e ∈ s₁.eblk c l, mat₁ e.2.2 = mat₂ e.2.2) :
    ∀ (path : List (Letter × ℕ)) (st : ℕ × ℕ × FM),
      path.foldl (vMStep s₁ R₁ Q₁ mat₁) st = path.foldl (vMStep s₂ R₂ Q₂ mat₂) st
  | [], _ => rfl
  | p :: ps, st => by
    simp only [List.foldl_cons]
    have hse : stepEntry s₁ Q₁ st.1 p = stepEntry s₂ Q₂ st.1 p := by simp only [stepEntry, heb, hQ]
    have hmat : mat₁ (stepEntry s₂ Q₂ st.1 p).2.2 = mat₂ (stepEntry s₂ Q₂ st.1 p).2.2 := by
      rw [← hse]
      rcases stepEntry_slot (s := s₁) (Q := Q₁) st.1 p with h1 | ⟨l, e, he, h2⟩
      · rw [h1, h0]
      · rw [h2, hm st.1 l e he]
    have e : vMStep s₁ R₁ Q₁ mat₁ st p = vMStep s₂ R₂ Q₂ mat₂ st p := by
      simp only [vMStep, hse, hmat, hR, hdim]
    rw [e]
    exact vMat_congr₂ heb hdim hR hQ h0 hm ps _

/-- **The reading `Γ_e` of a generator on two shapes** with the same decompositions, dimensions, paths and block
slots. -/
theorem gammaMat_congr₂ {lay₁ lay₂ : EvenLayout} {Nr₁ Nr₂ : NRoles} {A₁ A₂ : ℕ → FM}
    (heb : ∀ c l, s₁.eblk c l = s₂.eblk c l) (hdim : ∀ c, dimC s₁ c = dimC s₂ c) (hR : ∀ x, R₁.dim x = R₂.dim x)
    (hQ : ∀ a, Q₁.rem a = Q₂.rem a) (hN : ∀ k, Nr₁.path k = Nr₂.path k)
    (h0 : (evenAug s₁ lay₁).mat A₁ 0 = (evenAug s₂ lay₂).mat A₂ 0)
    (hm : ∀ c l, ∀ e ∈ s₁.eblk c l, (evenAug s₁ lay₁).mat A₁ e.2.2 = (evenAug s₂ lay₂).mat A₂ e.2.2)
    {g₁ g₂ : (ℕ × Letter × ℕ) × NFCoupon} (hg : g₁.1 = g₂.1) :
    gammaMat s₁ R₁ Q₁ lay₁ Nr₁ A₁ g₁ = gammaMat s₂ R₂ Q₂ lay₂ Nr₂ A₂ g₂ := by
  have hv := vMat_congr₂ (R₁ := R₁) (R₂ := R₂) heb hdim hR hQ h0 hm
  have hge : genEntry s₁ Q₁ g₁ = genEntry s₂ Q₂ g₂ := by simp only [genEntry, heb, hQ, hg]
  have hme : (evenAug s₁ lay₁).mat A₁ (genEntry s₂ Q₂ g₂).2.2 = (evenAug s₂ lay₂).mat A₂ (genEntry s₂ Q₂ g₂).2.2 := by
    rw [← hge]
    rcases genEntry_slot (s := s₁) (Q := Q₁) g₁ with h1 | ⟨c, l, e, he, h2⟩
    · rw [h1, h0]
    · rw [h2, hm c l e he]
  simp only [gammaMat, vMat, hge, hme, hv, hN, hg, hR, hdim]

end Congr

/-! ### The words of whole letters -/

section Words

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

/-- The dual word has the same total dimension. -/
theorem prod_dims_dualWord (dim : ℕ → ℕ) (W : Word) :
    (dimsOf dim (WordNode.dualWord W)).prod = (dimsOf dim W).prod := by
  simp [dimsOf, WordNode.dualWord, List.map_reverse, List.prod_reverse, Function.comp_def]

/-- The total dimension of an expanded word is the total whole dimension of the word. -/
theorem prod_dims_expandW (dim : ℕ → ℕ) (wl : ℕ → Word) :
    ∀ W : Word, (dimsOf dim (expandW wl W)).prod = (dimsOf (wholeDim dim wl) W).prod
  | [] => rfl
  | a :: W => by
    have ih := prod_dims_expandW dim wl W
    have ha : (dimsOf dim (wholeWord wl a)).prod = wholeDim dim wl a.1 := by
      unfold wholeWord wholeDim
      split_ifs
      · exact prod_dims_dualWord dim (wl a.1)
      · rfl
    show (dimsOf dim (wholeWord wl a ++ expandW wl W)).prod = (dimsOf (wholeDim dim wl) (a :: W)).prod
    rw [show dimsOf dim (wholeWord wl a ++ expandW wl W) = dimsOf dim (wholeWord wl a) ++ dimsOf dim (expandW wl W)
      from List.map_append, List.prod_append, ha, ih]
    simp [dimsOf]

/-- **The bank labels of a shore are not empty**: the vacuum current of the code model is a current of the bank. -/
theorem nonempty_labelL : Nonempty DL.Label := by
  obtain ⟨G, s, read⟩ := L.exists_codeProjector DL
  exact ⟨ActualCurrentBank.label (L.vacuumCurrent DL G s read)⟩

/-- The right label type is nonempty. -/
theorem nonempty_labelR : Nonempty DR.Label := by
  obtain ⟨G, s, read⟩ := T.exists_codeProjector DR
  exact ⟨ActualCurrentBank.label (T.vacuumCurrent DR G s read)⟩

end Words

namespace CertFrame

/-! ### Other terms of the completion generators -/

/-- **The frame with other terms of its completion generators.** -/
def withTerms (F : CertFrame) (T : ℕ → List FTerm) : CertFrame :=
  { F with gens := (List.range F.nG).map fun g => ((F.gen g).1, T g) }

section WithTerms

variable (F : CertFrame) (T : ℕ → List FTerm)

/-- Replacing the generator terms keeps the number of generators. -/
theorem nG_withTerms : (F.withTerms T).nG = F.nG := by
  simp [withTerms, nG]

/-- Replacing the generator terms keeps the key of every generator and installs the new terms. -/
theorem gen_withTerms {g : ℕ} (hg : g < F.nG) : (F.withTerms T).gen g = ((F.gen g).1, T g) := by
  show ((List.range F.nG).map fun g => ((F.gen g).1, T g)).getD g default = _
  rw [List.getD_eq_getElem _ _ (by simpa using hg), List.getElem_map, List.getElem_range]

/-- Replacing the generator terms keeps the key of every generator. -/
theorem gen_withTerms_fst (g : ℕ) : ((F.withTerms T).gen g).1 = (F.gen g).1 := by
  by_cases hg : g < F.nG
  · rw [F.gen_withTerms T hg]
  · show (((List.range F.nG).map fun g => ((F.gen g).1, T g)).getD g default).1 = (F.gens.getD g default).1
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by unfold nG at hg; omega)]

/-- Replacing the terms keeps the output words of generators. -/
theorem genOutW_withTerms (g : ℕ) : (F.withTerms T).genOutW g = F.genOutW g := by
  show pathWord (F.path ((F.withTerms T).gen g).1.1) ++ [((F.withTerms T).gen g).1.2.1] = _
  rw [gen_withTerms_fst]
  rfl

/-- Replacing the terms keeps the input words of generators. -/
theorem genInW_withTerms (g : ℕ) : (F.withTerms T).genInW g = F.genInW g := by
  show pathWord (F.path (F.bcode ((F.withTerms T).gen g).1.1 (pieceRem F.nN ((F.withTerms T).gen g).1.2.1)
    ((F.withTerms T).gen g).1.2.2)) = _
  rw [gen_withTerms_fst]
  rfl

/-- Replacing the generator terms keeps the word of every generator. -/
theorem genW_withTerms (g : ℕ) : (F.withTerms T).genW g = F.genW g := by
  show (F.withTerms T).genOutW g ++ bentW ((F.withTerms T).genInW g) = _
  rw [genOutW_withTerms, genInW_withTerms]
  rfl

/-- Replacing the terms keeps the unit dimensions. -/
theorem unitDims_withTerms : (F.withTerms T).unitDims = F.unitDims := by
  show F.unitsLetters ++ [1, F.wd F.edgeW] ++ F.unitsJn ++ F.unitsVn ++ (F.withTerms T).unitsGen =
    F.unitsLetters ++ [1, F.wd F.edgeW] ++ F.unitsJn ++ F.unitsVn ++ F.unitsGen
  congr 1
  show ((List.range (F.withTerms T).nG).flatMap fun g =>
      [F.wd ((F.withTerms T).genW g), F.wd ((F.withTerms T).genOutW g), F.wd ((F.withTerms T).genInW g)]) = _
  simp only [nG_withTerms, genW_withTerms, genOutW_withTerms, genInW_withTerms]
  rfl

/-- The names of the slots before the slots of the completion generators. -/
def preNames : List SlotName :=
  namesBase ++ F.namesLetters ++ F.namesUnits ++ F.namesCurs ++ F.namesStrs ++ F.namesVns ++ F.namesProds ++
    F.namesTrans ++ F.namesPieces ++ F.namesBlks

/-- The slot names are the leading names, the generator names and the action names. -/
theorem slotNames_eq : F.slotNames = F.preNames ++ (F.namesGens ++ F.namesActs) := by
  simp only [slotNames, preNames, List.append_assoc]

/-- Replacing the terms keeps the leading names. -/
theorem preNames_withTerms : (F.withTerms T).preNames = F.preNames := by
  show namesBase ++ F.namesLetters ++ (F.withTerms T).unitDims.flatMap (fun d => (List.range d).map (.unit d)) ++
    F.namesCurs ++ F.namesStrs ++ F.namesVns ++ F.namesProds ++ F.namesTrans ++ F.namesPieces ++ F.namesBlks = _
  rw [unitDims_withTerms]
  rfl

/-- Replacing the terms keeps the positions of the leading names. -/
theorem pos_withTerms {n : SlotName} (h : n ∈ F.preNames) : (F.withTerms T).pos n = F.pos n := by
  rw [pos_eq, pos_eq, (F.withTerms T).slotNames_eq, F.slotNames_eq, preNames_withTerms,
    List.idxOf_append_of_mem h, List.idxOf_append_of_mem h]

/-- Every block name is a leading name. -/
theorem mem_preNames_blk {c l k : ℕ} (hc : c ≤ F.nrem) (hl : l < F.nrem) (hk : k < F.bm c l) :
    SlotName.blk c l k ∈ F.preNames := by
  have h : SlotName.blk c l k ∈ F.namesBlks := List.mem_flatMap.2 ⟨c, List.mem_range.2 (by omega),
    List.mem_flatMap.2 ⟨l, List.mem_range.2 hl, List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩⟩⟩
  simp only [preNames, List.mem_append, h, or_true]

/-- The Hadamard slot is the first slot. -/
theorem pos_had : F.pos .had = 0 := by
  rw [pos_eq]
  exact List.idxOf_cons_self

/-- Replacing the terms keeps the encoding blocks. -/
theorem eblocks_withTerms : (F.withTerms T).eblocks = F.eblocks := by
  show ((List.range (F.nrem + 1)).map fun c => (List.range F.nrem).map fun l => (List.range (F.bm c l)).map fun k =>
    (F.bcode c l k, [0], (F.withTerms T).pos (.blk c l k))) = F.eblocks
  unfold eblocks
  refine List.map_congr_left fun c hc => List.map_congr_left fun l hl => List.map_congr_left fun k hk => ?_
  rw [List.mem_range] at hc hl hk
  rw [F.pos_withTerms T (F.mem_preNames_blk (by omega) hl hk)]

/-- Replacing the terms and the extra identities keeps the code dimensions. -/
theorem dimC_withTerms (ex ex₀ : List (List MTok × List MTok)) (c : ℕ) :
    dimC ((F.withTerms T).parts.shapeWith ex) c = dimC (F.parts.shapeWith ex₀) c := by
  rw [dimC_shape, dimC_shape]
  rfl

/-- Replacing the terms keeps the remainder codes. -/
theorem rem_withTerms (a : Letter) : (F.withTerms T).pRoles.rem a = F.pRoles.rem a := by
  unfold pRoles pieceRoles PRoles.rem
  rfl

/-- Replacing the terms keeps the paths. -/
theorem path_withTerms (k : ℕ) : (F.withTerms T).nRoles.path k = F.nRoles.path k := by
  unfold nRoles NRoles.path
  rfl

/-- **The readings `Γ_e` of the generators do not depend on the terms of the generators.** -/
theorem gammaMat_withTerms (ex ex₀ : List (List MTok × List MTok)) (M : SlotName → FM) (g : ℕ) :
    gammaMat ((F.withTerms T).parts.shapeWith ex) (F.withTerms T).roles (F.withTerms T).pRoles (F.withTerms T).lay
        (F.withTerms T).nRoles (slotA ((F.withTerms T).slots M)) ((F.withTerms T).genRole g) =
      gammaMat (F.parts.shapeWith ex₀) F.roles F.pRoles F.lay F.nRoles (slotA (F.slots M)) (F.genRole g) := by
  refine gammaMat_congr₂ (fun c l => ?_) (F.dimC_withTerms T ex ex₀) (fun x => ?_) (F.rem_withTerms T)
    (F.path_withTerms T) ?_ ?_ (F.gen_withTerms_fst T g)
  · show ((F.withTerms T).eblocks.getD c []).getD l [] = (F.eblocks.getD c []).getD l []
    rw [eblocks_withTerms]
  · rw [roles_dim, roles_dim]
    rfl
  · have e1 := (F.withTerms T).aug_pos ex ((F.withTerms T).agrees_self ex (F.withTerms T).lay M)
      (mem_had (F := F.withTerms T))
    have e2 := F.aug_pos ex₀ (F.agrees_self ex₀ F.lay M) (mem_had (F := F))
    rw [(F.withTerms T).pos_had] at e1
    rw [F.pos_had] at e2
    rw [e1, e2]
    rfl
  · intro c l e he
    by_cases hin : c ≤ F.nrem ∧ l < F.nrem
    · rw [(F.withTerms T).eblk_shape ex hin.1 hin.2, List.mem_map] at he
      obtain ⟨k, hk, rfl⟩ := he
      have hk' := List.mem_range.1 hk
      rw [(F.withTerms T).aug_pos ex ((F.withTerms T).agrees_self ex _ M)
          (mem_blk (F := F.withTerms T) hin.1 hin.2 hk'),
        F.pos_withTerms T (F.mem_preNames_blk hin.1 hin.2 hk'),
        F.aug_pos ex₀ (F.agrees_self ex₀ _ M) (mem_blk (F := F) hin.1 hin.2 hk')]
      rfl
    · rw [(F.withTerms T).eblk_shape_out ex hin] at he
      exact absurd he List.not_mem_nil

end WithTerms

/-! ### The completions at a frame -/

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {E : EvenTableLetters D DL DR C}

variable {F : CertFrame} (ex : List (List MTok × List MTok)) {M : SlotName → FM} {M' : ℕ → FM} {wl : ℕ → Word}
  {Q : RemData E} {K : KindObjs D.residuePalette} (bs : BlockSys Q K F.nN F.nL)

/-- **The blocks of a block system laid out in the frame** at every assignment agreeing with the slots, when the block
slots of the pairs of a name and a letter hold the blocks of the block system. -/
theorem laid_blk (hsz : ∀ r, Q.sz r = F.dims.getD r 0)
    (hbm : ∀ c ≤ F.nN, ∀ y : Letter, y.1 < F.nL → F.bm c (pieceRem F.nN y) = bs.m c y)
    (hbcode : ∀ c ≤ F.nN, ∀ y : Letter, y.1 < F.nL → ∀ k : Fin (bs.m c y),
      F.bcode c (pieceRem F.nN y) k = bs.code c y k)
    (hblk : ∀ c ≤ F.nN, ∀ y : Letter, y.1 < F.nL → ∀ k : Fin (bs.m c y),
      M (.blk c (pieceRem F.nN y) k) = (Q.family K).flat [.rem c, .rem (pieceRem F.nN y + 1)] [.rem (bs.code c y k)]
        (bs.e c y k))
    (hag : F.Agrees ex F.lay M M') : bs.Laid (F.parts.shapeWith ex) M' F.roles F.pRoles where
  dim := fun r => by rw [hsz r, dim_shape]
  len := length_letters F
  rem := fun y hy => by
    obtain ⟨x, b⟩ := y
    exact F.pRoles_rem hy b
  rdim := fun y hy => by
    obtain ⟨x, b⟩ := y
    rw [F.roles_dim_of_lt hy, dim_shape, F.dims_letter hy b]
  eblk := fun c hc y hy => by
    obtain ⟨x, b⟩ := y
    have hrem := pieceRem_lt (F := F) hy b
    have hcr : c ≤ F.nrem := by unfold nrem at hrem ⊢; simp only [pieceRem] at hrem; omega
    refine ⟨fun k => F.pos (.blk c (pieceRem F.nN (x, b)) k), ?_, fun k => ?_⟩
    · rw [F.eblk_shape ex hcr hrem, hbm c hc (x, b) hy, ← ofFn_eq_map_range]
      congr 1
      funext k
      rw [hbcode c hc (x, b) hy k]
    · have hk : k.val < F.bm c (pieceRem F.nN (x, b)) := by rw [hbm c hc (x, b) hy]; exact k.isLt
      have hm := mem_blk (F := F) hcr hrem hk
      have hd : ∀ r, Q.sz r = (F.parts.shapeWith ex).dim r := fun r => by rw [hsz r, dim_shape]
      refine ⟨F.pos_lt ex hm, ?_, ?_, ?_⟩
      · rw [F.rows_pos ex hm]
        show F.cdimF (F.bcode c (pieceRem F.nN (x, b)) k) = _
        rw [hbcode c hc (x, b) hy k, dimC_shape]
      · rw [F.cols_pos ex hm]
        rfl
      · rw [F.shape_mat_agree ex hag (F.pos_lt' hm), F.mat_pos ex M hm]
        show fbox _ _ (M (.blk c (pieceRem F.nN (x, b)) k)) = _
        rw [hblk c hc (x, b) hy k]
        have hb := (Q.family K).boxed_flat [.rem c, .rem (pieceRem F.nN (x, b) + 1)] [.rem (bs.code c (x, b) k)]
          (bs.e c (x, b) k)
        rw [RemData.eszL_one Q K hd, RemData.eszL_pair Q K hd] at hb
        have e : F.szOf (.blk c (pieceRem F.nN (x, b)) k) = (dimC (F.parts.shapeWith ex) (bs.code c (x, b) k),
            dimC (F.parts.shapeWith ex) c * dimC (F.parts.shapeWith ex) (pieceRem F.nN (x, b) + 1)) := by
          show (F.cdimF (F.bcode c (pieceRem F.nN (x, b)) k), _) = _
          rw [hbcode c hc (x, b) hy k]
          rfl
        rw [e]
        exact fbox_of_boxed hb

omit bs in
/-- The output word of the role of a generator at a node is its output word. -/
theorem genOut_genRole {g : ℕ} (hc : (F.gen g).1.1 ≤ F.nN) : genOut F.nRoles (F.genRole g) = F.genOutW g := by
  rw [genOut, genOutW, show (F.genRole g).1 = (F.gen g).1 from rfl, F.nRoles_path hc]

/-- When the block codes and counts agree, the input word of the role of a generator is its input
    word. -/
theorem genIn_genRole (hbcode : ∀ c ≤ F.nN, ∀ y : Letter, y.1 < F.nL → ∀ k : Fin (bs.m c y),
      F.bcode c (pieceRem F.nN y) k = bs.code c y k)
    (hbm : ∀ c ≤ F.nN, ∀ y : Letter, y.1 < F.nL → F.bm c (pieceRem F.nN y) = bs.m c y) {g : ℕ}
    (hc : (F.gen g).1.1 ≤ F.nN) (hy : (F.gen g).1.2.1.1 < F.nL)
    (hj : (F.gen g).1.2.2 < F.bm (F.gen g).1.1 (pieceRem F.nN (F.gen g).1.2.1)) :
    genIn (F.parts.shapeWith ex) F.pRoles F.nRoles (F.genRole g) = F.genInW g := by
  have hrem := pieceRem_lt (F := F) hy (F.gen g).1.2.1.2
  have hcr : (F.gen g).1.1 ≤ F.nrem := by unfold nrem at hrem ⊢; simp only [pieceRem] at hrem; omega
  have hcode : F.bcode (F.gen g).1.1 (pieceRem F.nN (F.gen g).1.2.1) (F.gen g).1.2.2 ≤ F.nN := by
    have hj' : (F.gen g).1.2.2 < bs.m (F.gen g).1.1 (F.gen g).1.2.1 := by
      rw [← hbm _ hc _ hy]; exact hj
    exact (le_of_eq (hbcode _ hc _ hy ⟨(F.gen g).1.2.2, hj'⟩)).trans (bs.code_le _ _ _)
  unfold genIn genEntry
  rw [show (F.genRole g).1 = (F.gen g).1 from rfl,
    show (F.gen g).1.2.1 = ((F.gen g).1.2.1.1, (F.gen g).1.2.1.2) from rfl, F.pRoles_rem hy,
    F.eblk_shape ex hcr hrem, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range]
  rw [F.nRoles_path hcode]
  rfl

/-- **The terms of the completion generators** (Section 42, Theorem 42.2 and Lemma 14.20): at a frame whose block slots
hold the blocks of a
block system with paths of every name, there are terms of every generator, at least one and at most the dimension of
its word, each the vacua of the flagged currents of two bank letters and an actual completed coupon natural for both
strands, such that with these terms the values of the generators are the readings `Γ_e` of their blocks. -/
theorem exists_genTerms (Mi : MirrorData D.residuePalette) (TF : TableFit E wl F) (TM : TableMats E wl M)
    (hN : Q.Names F.nN) (hQ : Q.Letters wl F.nN F.nL) (hsz : ∀ r, Q.sz r = F.dims.getD r 0)
    (hbm : ∀ c ≤ F.nN, ∀ y : Letter, y.1 < F.nL → F.bm c (pieceRem F.nN y) = bs.m c y)
    (hbcode : ∀ c ≤ F.nN, ∀ y : Letter, y.1 < F.nL → ∀ k : Fin (bs.m c y),
      F.bcode c (pieceRem F.nN y) k = bs.code c y k)
    (hpath : ∀ k ≤ F.nN, bs.PathOK 0 (F.path k) ∧ bs.endCode (F.path k) = k)
    (hblk : ∀ c ≤ F.nN, ∀ y : Letter, y.1 < F.nL → ∀ k : Fin (bs.m c y),
      M (.blk c (pieceRem F.nN y) k) = (Q.family K).flat [.rem c, .rem (pieceRem F.nN y + 1)] [.rem (bs.code c y k)]
        (bs.e c y k))
    (hgen : ∀ g < F.nG, (F.gen g).1.1 ≤ F.nN ∧ (F.gen g).1.2.1.1 < F.nL ∧
      (F.gen g).1.2.2 < F.bm (F.gen g).1.1 (pieceRem F.nN (F.gen g).1.2.1))
    (vi : ∀ s, TableBank DL DR s → ℕ) :
    ∃ (Tm : ℕ → List FTerm) (gnfd : ℕ → ℕ → DL.Label × DR.Label × (List ℕ → E.K.K) × ℂ),
      (∀ g < F.nG, Tm g ≠ [] ∧ (Tm g).length ≤ F.wd (F.genW g) ∧
        ∀ t < (Tm g).length, (Tm g).getD t default = (some (vi true (gnfd g t).2.1), some (vi false (gnfd g t).1))) ∧
      (∀ g < F.nG, ∀ t < (Tm g).length,
        E.ActualState (expandW wl (F.genW g) ++ [(E.bankN false (gnfd g t).1, false),
          (E.bankN true (gnfd g t).2.1, false)]) (gnfd g t).2.2.1 ∧
        ∀ sh, IsNaturalState E.dim q (E.pass sh) (expandW wl (F.genW g) ++ [(E.bankN false (gnfd g t).1, false),
          (E.bankN true (gnfd g t).2.1, false)]) (gnfd g t).2.2.1) ∧
      ∀ ex', CplValues E wl (F.withTerms Tm) ex' M gnfd := by
  classical
  obtain ⟨a₀⟩ := nonempty_labelL (DL := DL)
  obtain ⟨b₀⟩ := nonempty_labelR (DR := DR)
  have hag := F.agrees_self ([] : List (List MTok × List MTok)) F.lay M
  have W := F.wholeFill_frame [] TF TM hag
  have hl := laid_blk [] bs hsz hbm hbcode hblk hag
  have hpath' : ∀ k ≤ F.nN, bs.PathOK 0 (F.nRoles.path k) ∧ bs.endCode (F.nRoles.path k) = k := fun k hk => by
    rw [F.nRoles_path hk]; exact hpath k hk
  have hL : Q.Letters wl F.nN F.nL := hQ
  -- the expansion of every generator
  have hexp : ∀ g, ∃ (m : ℕ) (a : Fin m → DL.Label) (b : Fin m → DR.Label) (J : Fin m → List ℕ → E.K.K)
      (κ : Fin m → ℂ), g < F.nG → (0 < m ∧ m ≤ F.wd (F.genW g) ∧
        (∀ i, E.ActualState (expandW wl (F.genW g) ++ [(E.bankN false (a i), false), (E.bankN true (b i), false)])
          (J i)) ∧
        (∀ i sh, IsNaturalState E.dim q (E.pass sh) (expandW wl (F.genW g) ++
          [(E.bankN false (a i), false), (E.bankN true (b i), false)]) (J i)) ∧
        ∀ bb aa, Valid F.roles.dim (F.genOutW g) bb → Valid F.roles.dim (F.genInW g) aa →
          gammaMat (F.parts.shapeWith []) F.roles F.pRoles F.lay F.nRoles (slotA (F.slots M)) (F.genRole g)
              (flatOf (dimsOf F.roles.dim (F.genOutW g)) bb) (flatOf (dimsOf F.roles.dim (F.genInW g)) aa) =
            ∑ i, expTerm E (a i) (b i) (J i) (κ i) (expandI E.dim wl (F.genW g) (bb ++ aa.reverse))) := by
    intro g
    by_cases hg : g < F.nG
    · obtain ⟨hc, hy, hj⟩ := hgen g hg
      have hj' : (F.genRole g).1.2.2 < bs.m (F.genRole g).1.1 (F.genRole g).1.2.1 := by
        show (F.gen g).1.2.2 < bs.m (F.gen g).1.1 (F.gen g).1.2.1
        rw [← hbm _ hc _ hy]; exact hj
      have hy' : (F.genRole g).1.2.1.1 < F.nL := hy
      obtain ⟨m, a, b, J, κ, h1, h2, h3, h4, h5⟩ := bs.exists_genExpansionB Mi (lay := F.lay) hN hL W hl hpath'
        (F.genRole g) hc hy' hj'
      have hout := genOut_genRole (F := F) hc
      have hin := genIn_genRole [] bs hbcode hbm hc hy hj
      have hw : genOut F.nRoles (F.genRole g) ++ bentW (genIn (F.parts.shapeWith []) F.pRoles F.nRoles (F.genRole g)) =
          F.genW g := by rw [hout, hin]; rfl
      rw [hw] at h2 h3 h4
      refine ⟨m, a, b, J, κ, fun _ => ⟨h1, ?_, h3, h4, fun bb aa vb va => ?_⟩⟩
      · -- the number of terms
        refine h2.trans (le_of_eq ?_)
        rw [prod_dims_expandW]
        unfold wd dimsOf
        congr 1
        refine List.map_congr_left fun x hx => ?_
        have hx' : x.1 < F.nL := by
          simp only [genW, genOutW, genInW, List.mem_append, List.mem_singleton] at hx
          rcases hx with (hx | rfl) | hx
          · exact bs.pathOK_letters _ 0 (hpath _ hc).1 x hx
          · exact hy
          · simp only [bentW, List.mem_map, List.mem_reverse] at hx
            obtain ⟨x', hx', rfl⟩ := hx
            have hcode : F.bcode (F.gen g).1.1 (pieceRem F.nN (F.gen g).1.2.1) (F.gen g).1.2.2 ≤ F.nN :=
              (le_of_eq (hbcode _ hc _ hy ⟨(F.gen g).1.2.2, hj'⟩)).trans (bs.code_le _ _ _)
            exact bs.pathOK_letters _ 0 (hpath _ hcode).1 x' hx'
        rw [F.dimL_of_lt hx', TF.ldim _ hx']
      · rw [← hout] at vb
        rw [← hin] at va
        have := h5 bb aa vb va
        rw [hout, hin] at this
        exact this
    · exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun h => absurd h hg⟩
  choose m a b J κ hexp using hexp
  -- the terms and their data
  let Tm : ℕ → List FTerm := fun g => List.ofFn fun i : Fin (m g) => (some (vi true (b g i)), some (vi false (a g i)))
  let gnfd : ℕ → ℕ → DL.Label × DR.Label × (List ℕ → E.K.K) × ℂ := fun g t =>
    if h : t < m g then (a g ⟨t, h⟩, b g ⟨t, h⟩, J g ⟨t, h⟩, κ g ⟨t, h⟩) else (a₀, b₀, fun _ => 0, 0)
  have hgn : ∀ g t (h : t < m g), gnfd g t = (a g ⟨t, h⟩, b g ⟨t, h⟩, J g ⟨t, h⟩, κ g ⟨t, h⟩) := fun g t h => by
    simp only [gnfd, h, ↓reduceDIte]
  have hlen : ∀ g, (Tm g).length = m g := fun g => by simp [Tm]
  refine ⟨Tm, gnfd, fun g hg => ⟨?_, ?_, fun t ht => ?_⟩, fun g hg t ht => ?_, fun ex' g hg bb aa vb va => ?_⟩
  · intro h0
    have h1 := congrArg List.length h0
    rw [hlen, List.length_nil] at h1
    have h2 := (hexp g hg).1
    omega
  · rw [hlen]; exact (hexp g hg).2.1
  · rw [hlen] at ht
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact ht), List.getElem_ofFn, hgn g t ht]
  · rw [hlen] at ht
    rw [hgn g t ht]
    exact ⟨(hexp g hg).2.2.1 ⟨t, ht⟩, fun sh => (hexp g hg).2.2.2.1 ⟨t, ht⟩ sh⟩
  · rw [nG_withTerms] at hg
    obtain ⟨hc, hy, hj⟩ := hgen g hg
    have hgF : (F.withTerms Tm).gen g = ((F.gen g).1, Tm g) := F.gen_withTerms Tm hg
    have hout₁ : genOut (F.withTerms Tm).nRoles ((F.withTerms Tm).genRole g) = F.genOutW g := by
      rw [genOut, show ((F.withTerms Tm).genRole g).1 = ((F.withTerms Tm).gen g).1 from rfl, F.gen_withTerms_fst Tm g,
        show (F.withTerms Tm).nRoles.path = F.nRoles.path from rfl, F.nRoles_path hc]
      rfl
    have hin₁ : genIn ((F.withTerms Tm).parts.shapeWith ex') (F.withTerms Tm).pRoles (F.withTerms Tm).nRoles
        ((F.withTerms Tm).genRole g) = F.genInW g := by
      have h := genIn_genRole ex' (F := F.withTerms Tm) bs hbcode hbm (g := g)
        (by rw [F.gen_withTerms_fst Tm g]; exact hc) (by rw [F.gen_withTerms_fst Tm g]; exact hy)
        (by rw [F.gen_withTerms_fst Tm g]; exact hj)
      rw [h, genInW_withTerms]
    rw [hout₁] at vb
    rw [hin₁] at va
    have hdim : (F.withTerms Tm).roles.dim = F.roles.dim := by rw [roles_dim, roles_dim]; rfl
    rw [hdim] at vb va
    rw [hout₁, hin₁, hdim, F.gammaMat_withTerms Tm ex' [] M g, (hexp g hg).2.2.2.2 bb aa vb va, hgF,
      genW_withTerms]
    simp only
    rw [hlen, ← ofFn_eq_map_range, List.sum_ofFn]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hgn g i i.isLt]

end CertFrame

end SymPlGH.Decision.Even.Exist
