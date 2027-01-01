module

public import SymPlGH.Decision.Even.Exist.CertFrameRoles
public import SymPlGH.Decision.Even.Exist.ComplFill

/-!
# The completions of an even certificate at its frame

Section 42, the completions, at the frame of the certificate: the block slots of the pairs of a name and
a letter hold the flat reads of the blocks of a block system, the paths of the names are paths of the block system,
and every completion generator holds the sum of its terms: its map slots hold the completed coupons of its terms
(`genJM`) and its column the sum of the expansions of its terms (`genColM`). The reading `Γ_e` of a generator reads
only the block slots, so the expansions found at one assignment of the slots hold at every agreeing one
(`vMat_congr`, `gammaMat_congr`). At every assignment agreeing with these slots the completions are laid out and
filled (`laid_frame`, `complFill_frame`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert SymPlGH.Decision.Run
open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Decision.Branch SymPlGH.NativeOwner
open SymPlGH.Even.Support SymPlGH.Even.Support.NativeObject

/-! ### The readings of the generators read only the block slots -/

section Congr

variable {s : Shape} {R : EvenRoles} {Q : PRoles} {mat₁ mat₂ : ℕ → FM}

/-- The slot of every step entry is `0` or the slot of an encoding block entry. -/
theorem stepEntry_slot (c : ℕ) (p : Letter × ℕ) :
    (stepEntry s Q c p).2.2 = 0 ∨ ∃ l, ∃ e ∈ s.eblk c l, (stepEntry s Q c p).2.2 = e.2.2 := by
  unfold stepEntry
  by_cases h : p.2 < (s.eblk c (Q.rem p.1)).length
  · refine .inr ⟨Q.rem p.1, _, List.getElem_mem h, ?_⟩
    rw [List.getD_eq_getElem _ _ h]
  · rw [List.getD_eq_default _ _ (by omega)]
    exact .inl rfl

/-- The matrix walk along a path depends only on the unit slot and the block slots. -/
theorem vMat_congr (h0 : mat₁ 0 = mat₂ 0) (h : ∀ c l, ∀ e ∈ s.eblk c l, mat₁ e.2.2 = mat₂ e.2.2) :
    ∀ (path : List (Letter × ℕ)) (st : ℕ × ℕ × FM),
      path.foldl (vMStep s R Q mat₁) st = path.foldl (vMStep s R Q mat₂) st
  | [], _ => rfl
  | p :: ps, st => by
    simp only [List.foldl_cons]
    have e : vMStep s R Q mat₁ st p = vMStep s R Q mat₂ st p := by
      unfold vMStep
      rcases stepEntry_slot (s := s) (Q := Q) st.1 p with h1 | ⟨l, e, he, h2⟩
      · rw [h1, h0]
      · rw [h2, h st.1 l e he]
    rw [e]
    exact vMat_congr h0 h ps _

/-- The slot of every generator entry is `0` or the slot of an encoding block entry. -/
theorem genEntry_slot (g : (ℕ × Letter × ℕ) × NFCoupon) :
    (genEntry s Q g).2.2 = 0 ∨ ∃ c l, ∃ e ∈ s.eblk c l, (genEntry s Q g).2.2 = e.2.2 := by
  unfold genEntry
  by_cases h : g.1.2.2 < (s.eblk g.1.1 (Q.rem g.1.2.1)).length
  · refine .inr ⟨g.1.1, Q.rem g.1.2.1, _, List.getElem_mem h, ?_⟩
    rw [List.getD_eq_getElem _ _ h]
  · rw [List.getD_eq_default _ _ (by omega)]
    exact .inl rfl

/-- **The reading `Γ_e` of a generator reads only the block slots.** -/
theorem gammaMat_congr {lay : EvenLayout} {Nr : NRoles} {A₁ A₂ : ℕ → FM}
    (h0 : (evenAug s lay).mat A₁ 0 = (evenAug s lay).mat A₂ 0)
    (h : ∀ c l, ∀ e ∈ s.eblk c l, (evenAug s lay).mat A₁ e.2.2 = (evenAug s lay).mat A₂ e.2.2)
    (g : (ℕ × Letter × ℕ) × NFCoupon) : gammaMat s R Q lay Nr A₁ g = gammaMat s R Q lay Nr A₂ g := by
  have hm : (evenAug s lay).mat A₁ (genEntry s Q g).2.2 = (evenAug s lay).mat A₂ (genEntry s Q g).2.2 := by
    rcases genEntry_slot (s := s) (Q := Q) g with h1 | ⟨c, l, e, he, h2⟩
    · rw [h1, h0]
    · rw [h2, h c l e he]
  unfold gammaMat vMat
  simp only [vMat_congr h0 h, hm]

end Congr

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {E : EvenTableLetters D DL DR C}

namespace CertFrame

/-- `List.ofFn` of a function of the index is the map over `List.range`. -/
theorem ofFn_eq_map_range {α : Type} {m : ℕ} (g : ℕ → α) :
    List.ofFn (fun k : Fin m => g k.val) = (List.range m).map g := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

/-- The bank roles list the currents of the frame. -/
theorem map_curs (F : CertFrame) : F.bankRoles.curs.map (fun m => m.2.1) = F.curs.map fun m => m.2.1 := by
  rw [bank_curs, List.map_map]
  apply List.ext_getElem (by simp [nC])
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range, Function.comp, curRole, cur]
  rw [List.getD_eq_getElem _ _ (by simpa [nC] using h1)]

variable (E) (wl : ℕ → Word) (F : CertFrame)

/-- **The map slot of a term of a completion generator**: its completed coupon, scaled. -/
def genJM (gnfd : ℕ → ℕ → DL.Label × DR.Label × (List ℕ → E.K.K) × ℂ) (g t : ℕ) : FM := fun i c =>
  (gnfd g t).2.2.2 * E.K.complexEmbedding ((gnfd g t).2.2.1
    (expandI E.dim wl (F.genW g) (unflat (dimsOf F.dimL (F.genW g)) i) ++
      (expandI E.dim wl (F.termW ((F.gen g).2.getD t default))
        (unflat (dimsOf F.dimL (F.termW ((F.gen g).2.getD t default))) c)).reverse))

/-- **The column of a completion generator**: the sum of the expansions of its terms. -/
def genColM (gnfd : ℕ → ℕ → DL.Label × DR.Label × (List ℕ → E.K.K) × ℂ) (g : ℕ) : FM := fun i _ =>
  ((List.range (F.gen g).2.length).map fun t => expTerm E (gnfd g t).1 (gnfd g t).2.1 (gnfd g t).2.2.1 (gnfd g t).2.2.2
    (expandI E.dim wl (F.genW g) (unflat (dimsOf F.dimL (F.genW g)) i))).sum

/-- The data of the term in a slot: those of the map slot of the term, read from its name. -/
def nfdOf (gnfd : ℕ → ℕ → DL.Label × DR.Label × (List ℕ → E.K.K) × ℂ) :
    ℕ → DL.Label × DR.Label × (List ℕ → E.K.K) × ℂ := fun k =>
  match F.slotNames.getD k default with
  | .genJ g t => gnfd g t
  | _ => gnfd 0 0

variable {Q : RemData E} {K : KindObjs D.residuePalette} (bs : BlockSys Q K F.nN F.nL)

/-- **The frame fits the completions**: its names and letters are those of the block system, its blocks at the
pairs of a name and a letter are those of the block system, its paths are paths of the block system ending at their
names, and the terms of every generator are the vacua of the flagged currents of their two bank letters, with
completed coupons natural for both strands. -/
structure CplFit (vi : ∀ s, TableBank DL DR s → ℕ) (gnfd : ℕ → ℕ → DL.Label × DR.Label × (List ℕ → E.K.K) × ℂ) :
    Prop where
  sz : ∀ r, Q.sz r = F.dims.getD r 0
  bm : ∀ c ≤ F.nN, ∀ y : Letter, y.1 < F.nL → F.bm c (pieceRem F.nN y) = bs.m c y
  bcode : ∀ c ≤ F.nN, ∀ y : Letter, y.1 < F.nL → ∀ k : Fin (bs.m c y),
    F.bcode c (pieceRem F.nN y) k = bs.code c y k
  path : ∀ k ≤ F.nN, bs.PathOK 0 (F.path k) ∧ bs.endCode (F.path k) = k
  terms : ∀ g < F.nG, ∀ t < (F.gen g).2.length,
    (F.gen g).2.getD t default = (some (vi true (gnfd g t).2.1), some (vi false (gnfd g t).1))
  natural : ∀ g < F.nG, ∀ t < (F.gen g).2.length, ∀ sh, IsNaturalState E.dim q (E.pass sh)
    (expandW wl (F.genW g) ++ [(E.bankN false (gnfd g t).1, false), (E.bankN true (gnfd g t).2.1, false)])
    (gnfd g t).2.2.1

/-- **The matrices of the completions.** -/
structure CplMats (M : SlotName → FM) (gnfd : ℕ → ℕ → DL.Label × DR.Label × (List ℕ → E.K.K) × ℂ) : Prop where
  blk : ∀ c ≤ F.nN, ∀ y : Letter, y.1 < F.nL → ∀ k : Fin (bs.m c y),
    M (.blk c (pieceRem F.nN y) k) = (Q.family K).flat [.rem c, .rem (pieceRem F.nN y + 1)] [.rem (bs.code c y k)]
      (bs.e c y k)
  genJ : ∀ g t, M (.genJ g t) = genJM E wl F gnfd g t
  genCol : ∀ g, M (.genCol g) = genColM E wl F gnfd g

variable {E wl F bs} (ex : List (List MTok × List MTok)) {M : SlotName → FM} {M' : ℕ → FM}
  {vi : ∀ s, TableBank DL DR s → ℕ} {gnfd : ℕ → ℕ → DL.Label × DR.Label × (List ℕ → E.K.K) × ℂ} {d : CycCode}

/-- Under the agreement of two assignments, the matrices of the frame shape at its own slots agree. -/
theorem shape_mat_agree (hag : F.Agrees ex F.lay M M') {k : ℕ} (hk : k < F.parts.mats.length) :
    (F.parts.shapeWith ex).mat M' k = (F.parts.shapeWith ex).mat (slotA (F.slots M)) k := by
  rw [← evenAug_mat_old (F.parts.shapeWith ex) F.lay M' hk, hag k hk]

/-- **The blocks of the block system are laid out in the frame** at every assignment agreeing with the slots. -/
theorem laid_frame (CF : CplFit E wl F bs vi gnfd) (CPM : CplMats E wl F bs M gnfd) (hag : F.Agrees ex F.lay M M') :
    bs.Laid (F.parts.shapeWith ex) M' F.roles F.pRoles where
  dim := fun r => by rw [CF.sz r, dim_shape]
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
    · rw [F.eblk_shape ex hcr hrem, CF.bm c hc (x, b) hy, ← ofFn_eq_map_range]
      congr 1
      funext k
      rw [CF.bcode c hc (x, b) hy k]
    · have hk : k.val < F.bm c (pieceRem F.nN (x, b)) := by rw [CF.bm c hc (x, b) hy]; exact k.isLt
      have hm := mem_blk (F := F) hcr hrem hk
      have hd : ∀ r, Q.sz r = (F.parts.shapeWith ex).dim r := fun r => by rw [CF.sz r, dim_shape]
      refine ⟨F.pos_lt ex hm, ?_, ?_, ?_⟩
      · rw [F.rows_pos ex hm]
        show F.cdimF (F.bcode c (pieceRem F.nN (x, b)) k) = _
        rw [CF.bcode c hc (x, b) hy k, dimC_shape]
      · rw [F.cols_pos ex hm]
        rfl
      · rw [F.shape_mat_agree ex hag (F.pos_lt' hm), F.mat_pos ex M hm]
        show fbox _ _ (M (.blk c (pieceRem F.nN (x, b)) k)) = _
        rw [CPM.blk c hc (x, b) hy k]
        have hb := (Q.family K).boxed_flat [.rem c, .rem (pieceRem F.nN (x, b) + 1)] [.rem (bs.code c (x, b) k)]
          (bs.e c (x, b) k)
        rw [RemData.eszL_one Q K hd, RemData.eszL_pair Q K hd] at hb
        have e : F.szOf (.blk c (pieceRem F.nN (x, b)) k) = (dimC (F.parts.shapeWith ex) (bs.code c (x, b) k),
            dimC (F.parts.shapeWith ex) c * dimC (F.parts.shapeWith ex) (pieceRem F.nN (x, b) + 1)) := by
          show (F.cdimF (F.bcode c (pieceRem F.nN (x, b)) k), _) = _
          rw [CF.bcode c hc (x, b) hy k]
          rfl
        rw [e]
        exact fbox_of_boxed hb

/-- The normal form datum at the slot of a generator term is the given datum. -/
theorem nfdOf_genJ {g t : ℕ} (h : SlotName.genJ g t ∈ F.slotNames) : nfdOf E F gnfd (F.pos (.genJ g t)) = gnfd g t := by
  unfold nfdOf
  rw [pos_eq, slot_getD_idxOf h]

/-- The normal form datum at every term slot of a generator is the given datum. -/
theorem nfdOf_term {g t : ℕ} (h : SlotName.genJ g t ∈ F.slotNames) (v : FTerm) :
    nfdOf E F gnfd (F.term (.genJ g t) v).1 = gnfd g t := F.nfdOf_genJ h

/-- Every generator role of the frame is the role of some generator below `nG`. -/
theorem mem_nRoles_gens {g : (ℕ × Letter × ℕ) × NFCoupon} (h : g ∈ F.nRoles.2) : ∃ g' < F.nG, g = F.genRole g' := by
  rw [nRoles_gens, List.mem_map] at h
  obtain ⟨g', hg, rfl⟩ := h
  exact ⟨g', List.mem_range.1 hg, rfl⟩

/-- Every term of a generator role is the term of some listed term of the generator. -/
theorem mem_genRole_terms {g : ℕ} {t : NFTerm} (h : t ∈ (F.genRole g).2.2.2) :
    ∃ t' < (F.gen g).2.length, t = F.term (.genJ g t') ((F.gen g).2.getD t' default) := by
  simp only [genRole, List.mem_map, List.mem_range] at h
  obtain ⟨t', ht, rfl⟩ := h
  exact ⟨t', ht, rfl⟩

/-- Under the frame checks the output word of a generator role is its output word. -/
theorem genOut_eq (FO : F.FrameOK d) {g : ℕ} (hg : g < F.nG) : genOut F.nRoles (F.genRole g) = F.genOutW g := by
  rw [genOut, genOutW, show (F.genRole g).1 = (F.gen g).1 from rfl, F.nRoles_path (FO.gen_ok g hg).1]

/-- Under the frame checks the entry of a generator role is its block code, the reference and its
    block slot. -/
theorem genEntry_eq (FO : F.FrameOK d) {g : ℕ} (hg : g < F.nG) :
    genEntry (F.parts.shapeWith ex) F.pRoles (F.genRole g) =
      (F.bcode (F.gen g).1.1 (pieceRem F.nN (F.gen g).1.2.1) (F.gen g).1.2.2, [0],
        F.pos (.blk (F.gen g).1.1 (pieceRem F.nN (F.gen g).1.2.1) (F.gen g).1.2.2)) := by
  obtain ⟨h1, h2, h3, -, -⟩ := FO.gen_ok g hg
  have hrem := pieceRem_lt (F := F) h2 (F.gen g).1.2.1.2
  have hcr : (F.gen g).1.1 ≤ F.nrem := by unfold nrem at hrem ⊢; simp only [pieceRem] at hrem; omega
  unfold genEntry
  rw [show (F.genRole g).1 = (F.gen g).1 from rfl,
    show (F.gen g).1.2.1 = ((F.gen g).1.2.1.1, (F.gen g).1.2.1.2) from rfl,
    F.pRoles_rem h2, F.eblk_shape ex hcr hrem, List.getD_eq_getElem _ _ (by simpa using h3), List.getElem_map,
    List.getElem_range]

/-- Under the frame checks the input word of a generator role is its input word. -/
theorem genIn_eq (FO : F.FrameOK d) {g : ℕ} (hg : g < F.nG) :
    genIn (F.parts.shapeWith ex) F.pRoles F.nRoles (F.genRole g) = F.genInW g := by
  obtain ⟨h1, h2, h3, -, -⟩ := FO.gen_ok g hg
  have hrem := pieceRem_lt (F := F) h2 (F.gen g).1.2.1.2
  have hcr : (F.gen g).1.1 ≤ F.nrem := by unfold nrem at hrem ⊢; simp only [pieceRem] at hrem; omega
  rw [genIn, F.genEntry_eq ex FO hg, F.nRoles_path (FO.bcode_le _ hcr _ hrem _ h3)]
  rfl

/-- When the expanded terms of every generator give its completion matrix, the filled completion
    values hold at every node role. -/
theorem complFill_value
    (hval : ∀ g < F.nG, ∀ b a, Valid F.roles.dim (genOut F.nRoles (F.genRole g)) b →
      Valid F.roles.dim (genIn (F.parts.shapeWith ex) F.pRoles F.nRoles (F.genRole g)) a →
        ((List.range (F.gen g).2.length).map fun t => expTerm E (gnfd g t).1 (gnfd g t).2.1 (gnfd g t).2.2.1
          (gnfd g t).2.2.2 (expandI E.dim wl (F.genW g) (b ++ a.reverse))).sum =
        gammaMat (F.parts.shapeWith ex) F.roles F.pRoles F.lay F.nRoles (slotA (F.slots M)) (F.genRole g)
          (flatOf (dimsOf F.roles.dim (genOut F.nRoles (F.genRole g))) b)
          (flatOf (dimsOf F.roles.dim (genIn (F.parts.shapeWith ex) F.pRoles F.nRoles (F.genRole g))) a))
    (hag : F.Agrees ex F.lay M M') :
    ∀ g ∈ F.nRoles.2, ∀ b a, Valid F.roles.dim (genOut F.nRoles g) b →
      Valid F.roles.dim (genIn (F.parts.shapeWith ex) F.pRoles F.nRoles g) a →
        (g.2.2.2.map fun t => expTerm E (nfdOf E F gnfd t.1).1 (nfdOf E F gnfd t.1).2.1 (nfdOf E F gnfd t.1).2.2.1
          (nfdOf E F gnfd t.1).2.2.2 (expandI E.dim wl g.2.1 (b ++ a.reverse))).sum =
        gammaMat (F.parts.shapeWith ex) F.roles F.pRoles F.lay F.nRoles M' g
          (flatOf (dimsOf F.roles.dim (genOut F.nRoles g)) b)
          (flatOf (dimsOf F.roles.dim (genIn (F.parts.shapeWith ex) F.pRoles F.nRoles g)) a) := by
    intro g hg b a hb ha
    obtain ⟨g, hg', rfl⟩ := F.mem_nRoles_gens hg
    have e1 : ∀ k < F.parts.mats.length, (evenAug (F.parts.shapeWith ex) F.lay).mat M' k =
        (evenAug (F.parts.shapeWith ex) F.lay).mat (slotA (F.slots M)) k := fun k hk => by
      rw [hag k hk, evenAug_mat_old _ _ _ hk]
    have hold : ∀ c l, ∀ e ∈ (F.parts.shapeWith ex).eblk c l, e.2.2 < F.parts.mats.length := by
      intro c l e he
      by_cases hin : c ≤ F.nrem ∧ l < F.nrem
      · rw [F.eblk_shape ex hin.1 hin.2, List.mem_map] at he
        obtain ⟨k, hk, rfl⟩ := he
        exact F.pos_lt' (mem_blk hin.1 hin.2 (List.mem_range.1 hk))
      · rw [F.eblk_shape_out ex hin] at he
        exact absurd he List.not_mem_nil
    have h0 : 0 < F.parts.mats.length := by
      have := F.pos_lt' (n := .had) mem_had
      omega
    rw [gammaMat_congr (e1 0 h0) (fun c l e he => e1 _ (hold c l e he)), ← hval g hg' b a hb ha]
    simp only [genRole, List.map_map]
    refine congrArg List.sum ?_
    refine List.map_congr_left fun t ht => ?_
    simp only [Function.comp, F.nfdOf_term (mem_genJ hg' (List.mem_range.1 ht))]

/-- **The completions are filled** at every assignment agreeing with the slots. -/
theorem complFill_frame (FO : F.FrameOK d) (TF : TableFit E wl F) (TM : TableMats E wl M) {BD : BankDuals E}
    (BF : BankFit E BD wl F vi) (CF : CplFit E wl F bs vi gnfd) (CPM : CplMats E wl F bs M gnfd)
    (hval : ∀ g < F.nG, ∀ b a, Valid F.roles.dim (genOut F.nRoles (F.genRole g)) b →
      Valid F.roles.dim (genIn (F.parts.shapeWith ex) F.pRoles F.nRoles (F.genRole g)) a →
        ((List.range (F.gen g).2.length).map fun t => expTerm E (gnfd g t).1 (gnfd g t).2.1 (gnfd g t).2.2.1
          (gnfd g t).2.2.2 (expandI E.dim wl (F.genW g) (b ++ a.reverse))).sum =
        gammaMat (F.parts.shapeWith ex) F.roles F.pRoles F.lay F.nRoles (slotA (F.slots M)) (F.genRole g)
          (flatOf (dimsOf F.roles.dim (genOut F.nRoles (F.genRole g))) b)
          (flatOf (dimsOf F.roles.dim (genIn (F.parts.shapeWith ex) F.pRoles F.nRoles (F.genRole g))) a))
    (hag : F.Agrees ex F.lay M M') :
    bs.ComplFill (F.wholeFill_frame ex TF TM hag) (F.vacOfF vi) F.pRoles F.bankRoles F.nRoles (nfdOf E F gnfd) where
  laid := F.laid_frame ex CF CPM hag
  nN_eq := lay_nN F
  path := fun k hk => by rw [F.nRoles_path hk]; exact CF.path k hk
  pathZero := by rw [F.nRoles_path (Nat.zero_le _)]; exact FO.path_zero
  cover := by
    intro k hk x hx o j hj
    rw [length_letters] at hx
    have hrem := pieceRem_lt (F := F) hx o
    have hcr : k ≤ F.nrem := by unfold nrem at hrem ⊢; simp only [pieceRem] at hrem; omega
    rw [F.pRoles_rem hx o, F.eblk_shape ex hcr hrem] at hj
    simp only [List.length_map, List.length_range] at hj
    obtain ⟨g, hg, hg1⟩ := FO.gen_cover k hk x hx o j hj
    exact ⟨F.genRole g, by rw [nRoles_gens]; exact List.mem_map.2 ⟨g, List.mem_range.2 hg, rfl⟩, hg1⟩
  gen := by
    intro g hg
    obtain ⟨g, hg', rfl⟩ := F.mem_nRoles_gens hg
    obtain ⟨h1, h2, h3, -, -⟩ := FO.gen_ok g hg'
    have hrem := pieceRem_lt (F := F) h2 (F.gen g).1.2.1.2
    have hcr : (F.gen g).1.1 ≤ F.nrem := by unfold nrem at hrem ⊢; simp only [pieceRem] at hrem; omega
    refine ⟨h1, by rw [length_letters]; exact h2, ?_, ?_⟩
    · rw [show (F.genRole g).1 = (F.gen g).1 from rfl,
        show (F.gen g).1.2.1 = ((F.gen g).1.2.1.1, (F.gen g).1.2.1.2) from rfl, F.pRoles_rem h2,
        F.eblk_shape ex hcr hrem]
      simpa using h3
    · rw [F.genOut_eq FO hg', F.genIn_eq ex FO hg']
      rfl
  terms := by
    intro g hg t ht
    obtain ⟨g, hg', rfl⟩ := F.mem_nRoles_gens hg
    obtain ⟨t', ht', rfl⟩ := F.mem_genRole_terms ht
    rw [F.nfdOf_term (mem_genJ hg' ht'), CF.terms g hg' t' ht']
    exact ⟨rfl, rfl⟩
  natural := by
    intro g hg t ht sh
    obtain ⟨g, hg', rfl⟩ := F.mem_nRoles_gens hg
    obtain ⟨t', ht', rfl⟩ := F.mem_genRole_terms ht
    rw [F.nfdOf_term (mem_genJ hg' ht')]
    exact CF.natural g hg' t' ht' sh
  jmat := by
    intro g hg t ht i hi c hc
    obtain ⟨g, hg', rfl⟩ := F.mem_nRoles_gens hg
    obtain ⟨t', ht', rfl⟩ := F.mem_genRole_terms ht
    rw [F.nfdOf_term (mem_genJ hg' ht')]
    show (evenAug (F.parts.shapeWith ex) F.lay).mat M' (F.pos (.genJ g t')) i c = _
    rw [F.aug_pos_entry ex hag (mem_genJ hg' ht') hi hc]
    show M (.genJ g t') i c = _
    rw [CPM.genJ, genJM, ← termWord_term, roles_dim]
    rfl
  col := by
    intro g hg i hi
    obtain ⟨g, hg', rfl⟩ := F.mem_nRoles_gens hg
    show (evenAug (F.parts.shapeWith ex) F.lay).mat M' (F.pos (.genCol g)) i 0 = _
    rw [F.aug_pos_entry ex hag (mem_genCol hg') hi Nat.zero_lt_one]
    show M (.genCol g) i 0 = _
    rw [CPM.genCol, genColM, roles_dim]
    simp only [genRole, List.map_map]
    refine congrArg List.sum ?_
    refine List.map_congr_left fun t ht => ?_
    simp only [Function.comp, F.nfdOf_term (mem_genJ hg' (List.mem_range.1 ht))]
  value := F.complFill_value ex hval hag
  vac := by
    intro sh N
    obtain ⟨h1, h2, -, -⟩ := BF.vac sh N
    exact ⟨F.curRole (vi sh N), mem_curRole h1, h2, rfl, rfl⟩
  cat := by
    intro g hg t ht
    rw [catGens_shape]
    exact mem_catGens_compl (List.mem_flatMap.2 ⟨g, hg, List.mem_map.2 ⟨t, ht, rfl⟩⟩)
  curLetters := by
    rw [map_curs]
    exact FO.cur_nodup

/-- **The laws of the completions.** -/
theorem complLaws_frame (Mi : MirrorData D.residuePalette) (FO : F.FrameOK d) (TF : TableFit E wl F)
    (TM : TableMats E wl M) {BD : BankDuals E} (BF : BankFit E BD wl F vi) (BM : BankMats E BD wl F M)
    (CF : CplFit E wl F bs vi gnfd) (CPM : CplMats E wl F bs M gnfd)
    (hval : ∀ g < F.nG, ∀ b a, Valid F.roles.dim (genOut F.nRoles (F.genRole g)) b →
      Valid F.roles.dim (genIn (F.parts.shapeWith ex) F.pRoles F.nRoles (F.genRole g)) a →
        ((List.range (F.gen g).2.length).map fun t => expTerm E (gnfd g t).1 (gnfd g t).2.1 (gnfd g t).2.2.1
          (gnfd g t).2.2.2 (expandI E.dim wl (F.genW g) (b ++ a.reverse))).sum =
        gammaMat (F.parts.shapeWith ex) F.roles F.pRoles F.lay F.nRoles (slotA (F.slots M)) (F.genRole g)
          (flatOf (dimsOf F.roles.dim (genOut F.nRoles (F.genRole g))) b)
          (flatOf (dimsOf F.roles.dim (genIn (F.parts.shapeWith ex) F.pRoles F.nRoles (F.genRole g))) a))
    (hag : F.Agrees ex F.lay M M') :
    ComplLaws (F.parts.shapeWith ex) F.roles F.pRoles F.lay F.bankRoles F.nRoles M' :=
  bs.complLaws_of_fill Mi (F.wholeFill_frame ex TF TM hag) (F.vacFill_frame ex FO BF BM hag)
    (F.complFill_frame ex FO TF TM BF CF CPM hval hag)

/-- A list without duplicates passes the distinctness check. -/
theorem distinctB_of_nodup {β : Type} [DecidableEq β] : ∀ {l : List β}, l.Nodup → distinctB l = true
  | [], _ => rfl
  | x :: l, h => by
    rw [List.nodup_cons] at h
    simp only [distinctB, List.tails_cons, List.all_cons, Bool.and_eq_true] at ⊢
    refine ⟨?_, distinctB_of_nodup h.2⟩
    simp only [List.tail_cons, List.head?_cons, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      Option.some.injEq]
    exact fun y hy hyx => h.1 (hyx ▸ hy)

/-- **The name roles pass their check.** -/
theorem complOK_frame (FO : F.FrameOK d) (CF : CplFit E wl F bs vi gnfd) (CPM : CplMats E wl F bs M gnfd)
    (hag : F.Agrees ex F.lay M (slotA (F.slots M))) :
    complOK (F.parts.shapeWith ex) F.roles F.pRoles F.lay F.bankRoles F.nRoles = true := by
  have hl := F.laid_frame ex CF CPM hag
  unfold complOK
  refine band (band (band (band (band (rolesOK_frame ex FO) (decide_eq_true ?_)) (distinctB_of_nodup ?_)) ?_) ?_) ?_
  · rw [F.nRoles_path (Nat.zero_le _)]; exact FO.path_zero
  · rw [map_curs]; exact FO.cur_nodup
  · refine List.all_eq_true.2 fun k hk => ?_
    rw [List.mem_range, lay_nN] at hk
    obtain ⟨h1, h2⟩ := bs.pathOK_of hl (CF.path k (by omega)).1
    rw [F.nRoles_path (by omega)]
    exact band h1 (decide_eq_true (h2.trans (CF.path k (by omega)).2))
  · refine List.all_eq_true.2 fun k hk => List.all_eq_true.2 fun x hx => List.all_eq_true.2 fun b _ =>
      List.all_eq_true.2 fun j hj => ?_
    rw [List.mem_range, lay_nN] at hk
    rw [List.mem_range, length_letters] at hx
    have hrem := pieceRem_lt (F := F) hx b
    have hcr : k ≤ F.nrem := by unfold nrem at hrem ⊢; simp only [pieceRem] at hrem; omega
    rw [List.mem_range, F.pRoles_rem hx b, F.eblk_shape ex hcr hrem] at hj
    simp only [List.length_map, List.length_range] at hj
    obtain ⟨g, hg, hg1⟩ := FO.gen_cover k (by omega) x hx b j hj
    exact List.any_eq_true.2 ⟨F.genRole g, by rw [nRoles_gens]; exact List.mem_map.2 ⟨g, List.mem_range.2 hg, rfl⟩,
      decide_eq_true hg1⟩
  · refine List.all_eq_true.2 fun g hg => ?_
    obtain ⟨g, hg', rfl⟩ := F.mem_nRoles_gens hg
    obtain ⟨h1, h2, h3, h4, h5⟩ := FO.gen_ok g hg'
    have hrem := pieceRem_lt (F := F) h2 (F.gen g).1.2.1.2
    have hcr : (F.gen g).1.1 ≤ F.nrem := by unfold nrem at hrem ⊢; simp only [pieceRem] at hrem; omega
    have hE := F.genEntry_eq ex FO hg'
    have hblk := mem_blk (F := F) hcr hrem h3
    have hu := gen_unit (F := F) hg'
    have hletters : ∀ a ∈ F.genW g, a.1 < F.nL := by
      intro a ha
      simp only [genW, genOutW, genInW, List.mem_append, List.mem_singleton] at ha
      rcases ha with (ha | rfl) | ha
      · exact FO.path_lt _ h1 a ha
      · exact h2
      · simp only [bentW, List.mem_map, List.mem_reverse] at ha
        obtain ⟨a', ha', rfl⟩ := ha
        exact FO.path_lt _ (FO.bcode_le _ hcr _ hrem _ h3) a' ha'
    have hne : (F.genRole g).2.2.2 ≠ [] := by
      simp only [genRole, ne_eq, List.map_eq_nil_iff, List.range_eq_nil]
      intro h0
      exact h4 (List.eq_nil_of_length_eq_zero h0)
    have hlen : (F.genRole g).1.2.1.1 < F.roles.letters.length := by rw [length_letters]; exact h2
    refine band (band (band (band (band (band (band (band (band (band (decide_eq_true h1) (decide_eq_true hlen))
      (decide_eq_true ?_)) (decide_eq_true ?_)) ?_) (decide_eq_true ?_)) ?_) ?_) ?_) ?_) ?_
    · rw [show (F.genRole g).1 = (F.gen g).1 from rfl,
        show (F.gen g).1.2.1 = ((F.gen g).1.2.1.1, (F.gen g).1.2.1.2) from rfl, F.pRoles_rem h2,
        F.eblk_shape ex hcr hrem]
      simpa using h3
    · rw [hE, lay_nN]; exact FO.bcode_le _ hcr _ hrem _ h3
    · rw [hE]
      refine slotSizeB_of ex hblk rfl ?_
      show F.cdimF (F.gen g).1.1 * F.cdimF (pieceRem F.nN (F.gen g).1.2.1 + 1) = _
      rw [show F.cdimF (pieceRem F.nN (F.gen g).1.2.1 + 1) = F.dims.getD (pieceRem F.nN (F.gen g).1.2.1) 0 from rfl,
        show (F.gen g).1.2.1 = ((F.gen g).1.2.1.1, (F.gen g).1.2.1.2) from rfl, F.dims_letter h2,
        ← F.roles_dim_of_lt h2]
      rfl
    · rw [F.genOut_eq FO hg', F.genIn_eq ex FO hg']
      rfl
    · refine nfOK_frame ex FO (C := .genCol g) hne hletters rfl (mem_genCol hg') rfl ?_ hu.1
      intro t ht
      obtain ⟨t', ht', rfl⟩ := F.mem_genRole_terms ht
      have hv := h5 ((F.gen g).2.getD t' default) (by rw [List.getD_eq_getElem _ _ ht']; exact List.getElem_mem ht')
      exact ⟨_, _, rfl, mem_genJ hg' ht', rfl, (termOK_lt hv).1, (termOK_lt hv).2⟩
    · simp only [unitsB]; rw [wdim_roles]; exact unitsAll_of ex hu.1
    · rw [F.genOut_eq FO hg']; simp only [unitsB]; rw [wdim_roles]; exact unitsAll_of ex hu.2.1
    · rw [F.genIn_eq ex FO hg']; simp only [unitsB]; rw [wdim_roles]; exact unitsAll_of ex hu.2.2
    · refine List.all_eq_true.2 fun t ht => ?_
      obtain ⟨t', ht', rfl⟩ := F.mem_genRole_terms ht
      have hv := h5 ((F.gen g).2.getD t' default) (by rw [List.getD_eq_getElem _ _ ht']; exact List.getElem_mem ht')
      refine band (vacInBank_term hv) (memE_of_mem ?_)
      rw [catGens_shape]
      exact mem_catGens_compl (List.mem_flatMap.2 ⟨F.genRole g, hg, List.mem_map.2 ⟨_, ht, rfl⟩⟩)

end CertFrame

end SymPlGH.Decision.Even.Exist
