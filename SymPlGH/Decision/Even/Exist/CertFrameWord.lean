module

public import SymPlGH.Decision.Even.Exist.CertFrameCompl
public import SymPlGH.Decision.Even.Exist.ComplNative

/-!
# The word laws of an even certificate at its frame

Section 42 (a unitary decomposition of every product of two remainders into names; all
elementary and initial old maps and the other decomposition comparisons belong after encoding) and Theorem 42.2 (one
name is chosen for each class of simple summands of old words, with the tensor unit for zero, and native unitary
decompositions; the elementary and initial maps are native by Lemma 14.20 and the actualness of the vacua),
at the frame of the certificate.

The matrices of the certificate are the slots of the frame cut to their sizes (`boxA`); they agree with the slots on
every old slot (`agrees_boxA`). The block slots of every pair of a code and a remainder hold the flat reads of native
coisometries onto the names of their codes whose squares sum to the identity (`BlkFit`), so the decompositions of the
shape are blocks of the remainders (`blocksAt_frame`). Every generator of the whole category sits in an old slot of the
sizes of its words, with codes of the frame (`genFacts_frame`), and is a member of the native class of the remainders:
the maps of the coupons in normal form (`genN_cpn`, by `RemData.mem_nc_nf`), the vacua, products and transports of the
banks (`genN_vac`, `genN_prod`, `genN_trans`), the cups (`genN_cup`), the blocks by their native coisometries
(`genN_blk`), and the maps of the terms of the completion generators, completed coupons that are actual states
(`genN_compl`, by `RemData.mem_nc_exp`). With the names of the remainders the word laws hold (`wordLaws_frame`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert SymPlGH.Decision.Run
open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Decision.Branch SymPlGH.NativeOwner
open SymPlGH.Even.Support SymPlGH.Even.Support.NativeObject Matrix
open scoped Matrix BigOperators

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {E : EvenTableLetters D DL DR C} {St : Bool → Type} {Cat : Type} [∀ s, Fintype (St s)] [Fintype Cat]
  {I : EvenTableInputs E St Cat} {FD : I.FieldDecoderSquares} {typing : RouteTyping}
  {block : ℕ → ℕ → D.presentation.field.K} {field : Bool → ℕ → ℕ → D.presentation.field.K}

namespace CertFrame

/-! ### The matrices of the certificate -/

section Box

variable (F : CertFrame) (ex : List (List MTok × List MTok))

/-- **The matrices of the certificate**: the slots of the frame cut to their sizes. -/
def boxA (M : SlotName → FM) : ℕ → FM := (F.parts.shapeWith ex).mat (slotA (F.slots M))

/-- The boxed assignment `boxA` is boxed at the listed sizes of every slot. -/
theorem boxed_boxA (M : SlotName → FM) (k : ℕ) :
    Boxed ((F.parts.shapeWith ex).rows k) ((F.parts.shapeWith ex).cols k) (F.boxA ex M k) :=
  boxed_fbox _ _ _

/-- The frame shape reads the same matrices from `boxA` as from the slot assignment. -/
theorem mat_boxA (M : SlotName → FM) (k : ℕ) :
    (F.parts.shapeWith ex).mat (F.boxA ex M) k = (F.parts.shapeWith ex).mat (slotA (F.slots M)) k :=
  fbox_fbox' _ _ _

/-- **The matrices of the certificate agree with the slots** on every old slot. -/
theorem agrees_boxA (lay : EvenLayout) (M : SlotName → FM) : F.Agrees ex lay M (F.boxA ex M) := fun k hk => by
  rw [evenAug_mat_old _ lay _ hk, mat_boxA]

end Box

/-! ### Words of letters of the frame -/

section Words

variable {F : CertFrame} {d : CycCode}

/-- The remainder codes of a word of frame letters are the shifted piece remainders. -/
theorem remCodes_eq {W : Word} (hW : ∀ a ∈ W, a.1 < F.nL) :
    remCodes F.pRoles W = W.map fun a => pieceRem F.nN a + 1 :=
  List.map_congr_left fun a ha => by
    obtain ⟨x, b⟩ := a
    rw [F.pRoles_rem (hW _ ha) b]

/-- The remainder letters of the remainder codes of a word are the remainder letters of its piece
    remainders. -/
theorem map_rem_remCodes {W : Word} (hW : ∀ a ∈ W, a.1 < F.nL) :
    (remCodes F.pRoles W).map ELtr.rem = remLtrs (W.map (pieceRem F.nN)) := by
  rw [remCodes_eq hW, remLtrs, List.map_map, List.map_map]
  rfl

/-- The remainder codes of a word of frame letters are at most the number of remainders. -/
theorem remCodes_le {W : Word} (hW : ∀ a ∈ W, a.1 < F.nL) : ∀ c ∈ remCodes F.pRoles W, c ≤ F.nrem := by
  intro c hc
  rw [remCodes_eq hW, List.mem_map] at hc
  obtain ⟨⟨x, b⟩, ha, rfl⟩ := hc
  have := pieceRem_lt (F := F) (x := x) (hW _ ha) b
  omega

/-- The size of the remainder codes of a word is its role dimension. -/
theorem gsz_remCodes (ex : List (List MTok × List MTok)) {W : Word} (hW : ∀ a ∈ W, a.1 < F.nL) :
    gsz (F.parts.shapeWith ex) (remCodes F.pRoles W) = wdim F.roles W := by
  rw [gsz, remCodes_eq hW, wdim, dimsOf, List.map_map]
  congr 1
  refine List.map_congr_left fun a ha => ?_
  obtain ⟨x, b⟩ := a
  rw [Function.comp_apply, dimC_shape, cdimF, ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel,
    F.dims_letter (hW _ ha) b, F.roles_dim_of_lt (hW _ ha)]

/-- Under the frame checks every letter of a junction word is a frame letter. -/
theorem jnW_lt (FO : F.FrameOK d) {sh : Bool} {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ F.N) :
    ∀ a ∈ F.jnW sh j, a.1 < F.nL := by
  have hp := predGrade_le FO.N_pos h1 hj
  intro a ha
  simp only [jnW, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact FO.xs_lt sh j h1 hj
  · exact FO.xs_lt sh 1 le_rfl FO.N_pos
  · exact FO.xs_lt sh _ hp.1 hp.2

/-- Under the frame checks every letter of a vertex word is a frame letter. -/
theorem vnW_lt (FO : F.FrameOK d) {sh : Bool} {n : ℕ} (hn : n < F.nV sh) : ∀ a ∈ F.vnW sh n, a.1 < F.nL := by
  have hv := FO.vn_ok sh n hn
  intro a ha
  simp only [vnW, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact FO.xs_lt sh _ hv.1 hv.2.1
  · exact hv.2.2.1

/-- Under the frame checks every letter of the edge word is a frame letter. -/
theorem edgeW_lt (FO : F.FrameOK d) : ∀ a ∈ F.edgeW, a.1 < F.nL := by
  intro a ha
  simp only [edgeW, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact FO.xs_lt true 1 le_rfl FO.N_pos
  · exact FO.xs_lt false 1 le_rfl FO.N_pos

/-- Under the frame checks every letter of the word of a valid term is a frame letter. -/
theorem termW_lt (FO : F.FrameOK d) {v : FTerm} (h1 : ∀ i, v.1 = some i → i < F.nC)
    (h2 : ∀ i, v.2 = some i → i < F.nC) : ∀ a ∈ F.termW v, a.1 < F.nL := by
  obtain ⟨v₁, v₂⟩ := v
  intro a ha
  simp only [termW, List.mem_append] at ha
  rcases ha with ha | ha
  · cases v₁ with
    | none => simp at ha
    | some i =>
      simp only [Option.elim, List.mem_singleton] at ha
      rw [ha]
      exact FO.cur_lt i (h1 i rfl)
  · cases v₂ with
    | none => simp at ha
    | some i =>
      simp only [Option.elim, List.mem_singleton] at ha
      rw [ha]
      exact FO.cur_lt i (h2 i rfl)

/-- Under the frame checks every letter of a generator word is a frame letter. -/
theorem genW_lt (FO : F.FrameOK d) {g : ℕ} (hg : g < F.nG) : ∀ a ∈ F.genW g, a.1 < F.nL := by
  obtain ⟨h1, h2, h3, -, -⟩ := FO.gen_ok g hg
  have hrem := pieceRem_lt (F := F) h2 (F.gen g).1.2.1.2
  have hcr : (F.gen g).1.1 ≤ F.nrem := by unfold nrem at hrem ⊢; simp only [pieceRem] at hrem; omega
  intro a ha
  simp only [genW, genOutW, genInW, List.mem_append, List.mem_singleton] at ha
  rcases ha with (ha | rfl) | ha
  · exact FO.path_lt _ h1 a ha
  · exact h2
  · simp only [bentW, List.mem_map, List.mem_reverse] at ha
    obtain ⟨a', ha', rfl⟩ := ha
    exact FO.path_lt _ (FO.bcode_le _ hcr _ hrem _ h3) a' ha'

/-- **The coupons of the frame**: one term of a well-formed frame term in a map slot of the sizes of the words of the
coupon, whose letters are letters of the frame. -/
theorem mem_cpn_all_slot (FO : F.FrameOK d) {cp : NFCoupon} (h : cp ∈ F.cpnRoles.all) :
    ∃ J v, cp.2.2 = [F.term J v] ∧ F.TermOK v ∧ J ∈ F.slotNames ∧
      F.szOf J = (wdim F.roles cp.1, wdim F.roles (termWord (F.term J v))) ∧ ∀ a ∈ cp.1, a.1 < F.nL := by
  simp only [CpnRoles.all, List.mem_append, List.mem_map, List.mem_singleton] at h
  rcases h with (((h | h) | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩) | rfl
  · rw [cpn_jns, List.mem_map] at h
    obtain ⟨j, hj, rfl⟩ := h
    have hj' := List.mem_range.1 hj
    exact ⟨_, _, rfl, FO.jn_term false (j + 1) (by omega) (by omega),
      (mem_strs (F := F) (sh := false) (j := j + 1) (by omega) (by omega)).2.2.2, rfl,
      jnW_lt FO (by omega) (by omega)⟩
  · rw [cpn_jns, List.mem_map] at h
    obtain ⟨j, hj, rfl⟩ := h
    have hj' := List.mem_range.1 hj
    exact ⟨_, _, rfl, FO.jn_term true (j + 1) (by omega) (by omega),
      (mem_strs (F := F) (sh := true) (j := j + 1) (by omega) (by omega)).2.2.2, rfl,
      jnW_lt FO (by omega) (by omega)⟩
  · rw [cpn_vns, List.mem_map] at hv
    obtain ⟨n, hn, rfl⟩ := hv
    have hn' := List.mem_range.1 hn
    exact ⟨_, _, rfl, (FO.vn_ok false n hn').2.2.2.2, (mem_vns hn').2.2, rfl, vnW_lt FO hn'⟩
  · rw [cpn_vns, List.mem_map] at hv
    obtain ⟨n, hn, rfl⟩ := hv
    have hn' := List.mem_range.1 hn
    exact ⟨_, _, rfl, (FO.vn_ok true n hn').2.2.2.2, (mem_vns hn').2.2, rfl, vnW_lt FO hn'⟩
  · exact ⟨_, _, rfl, FO.edge_term, mem_edgeJ, rfl, edgeW_lt FO⟩

end Words

/-! ### The integer facts of the generators -/

section Facts

variable (F : CertFrame) (ex : List (List MTok × List MTok))

/-- **The integer facts of a generator**: its slot is old, its codes are codes of the frame, and its slot has the
sizes of its words. -/
def GenFacts (g : List ℕ × List ℕ × ℕ) : Prop :=
  g.2.2 < F.parts.mats.length ∧ (∀ c ∈ g.1 ++ g.2.1, c ≤ F.nrem) ∧
    (F.parts.shapeWith ex).rows g.2.2 = gsz (F.parts.shapeWith ex) g.2.1 ∧
    (F.parts.shapeWith ex).cols g.2.2 = gsz (F.parts.shapeWith ex) g.1

variable {F} {d : CycCode}

/-- A slot name of size matching two frame words gives the generator facts of their remainder
    codes. -/
theorem genFacts_of {X Y : Word} {n : SlotName} (hn : n ∈ F.slotNames) (hX : ∀ a ∈ X, a.1 < F.nL)
    (hY : ∀ a ∈ Y, a.1 < F.nL) (hsz : F.szOf n = (wdim F.roles Y, wdim F.roles X)) :
    F.GenFacts ex (remCodes F.pRoles X, remCodes F.pRoles Y, F.pos n) := by
  refine ⟨F.pos_lt' hn, fun c hc => ?_, ?_, ?_⟩
  · rcases List.mem_append.1 hc with hc | hc
    · exact remCodes_le hX c hc
    · exact remCodes_le hY c hc
  · show (F.parts.shapeWith ex).rows (F.pos n) = gsz (F.parts.shapeWith ex) (remCodes F.pRoles Y)
    rw [F.rows_pos ex hn, hsz, gsz_remCodes ex hY]
  · show (F.parts.shapeWith ex).cols (F.pos n) = gsz (F.parts.shapeWith ex) (remCodes F.pRoles X)
    rw [F.cols_pos ex hn, hsz, gsz_remCodes ex hX]

/-- Every coupon generator has the generator facts. -/
theorem genFacts_cpn (FO : F.FrameOK d) {g : List ℕ × List ℕ × ℕ} (hg : g ∈ F.cpnGens) : F.GenFacts ex g := by
  simp only [cpnGens, List.mem_flatMap, List.mem_map] at hg
  obtain ⟨cp, hcp, t, ht, rfl⟩ := hg
  obtain ⟨J, v, hcp2, hv, hJm, hJs, hlet⟩ := mem_cpn_all_slot FO hcp
  rw [hcp2, List.mem_singleton] at ht
  subst ht
  rw [termWord_term] at hJs ⊢
  exact genFacts_of ex hJm (termW_lt FO (termOK_lt hv).1 (termOK_lt hv).2) hlet hJs

/-- Every vacuum generator has the generator facts. -/
theorem genFacts_vac (FO : F.FrameOK d) {g : List ℕ × List ℕ × ℕ} (hg : g ∈ F.vacGens) : F.GenFacts ex g := by
  simp only [vacGens, List.mem_map] at hg
  obtain ⟨m, hm, rfl⟩ := hg
  obtain ⟨i, hi, rfl⟩ := mem_bank_curs hm
  have hx := FO.cur_lt i hi
  exact genFacts_of ex (X := []) (Y := [(F.cur i).2.1]) (mem_vac hi) (fun a ha => absurd ha List.not_mem_nil)
    (fun a ha => by rw [List.mem_singleton.1 ha]; exact hx) (by simp [szOf, wdim, dimsOf])

/-- Every product generator has the generator facts. -/
theorem genFacts_prod (FO : F.FrameOK d) {g : List ℕ × List ℕ × ℕ} (hg : g ∈ F.prodGens) : F.GenFacts ex g := by
  simp only [prodGens, List.mem_map] at hg
  obtain ⟨p, hp, rfl⟩ := hg
  rw [bank_prods, List.mem_map] at hp
  obtain ⟨p, hp, rfl⟩ := hp
  have hp' := FO.prod_ok p (List.mem_range.1 hp)
  have e1 : F.bankRoles.cur (F.prodRole p).1 = F.curRole (F.prod p).1 := F.bank_cur hp'.1
  have e2 : F.bankRoles.cur (F.prodRole p).2.1 = F.curRole (F.prod p).2.1 := F.bank_cur hp'.2.1
  have e3 : F.bankRoles.cur (F.prodRole p).2.2.1 = F.curRole (F.prod p).2.2 := F.bank_cur hp'.2.2.1
  rw [e1, e2, e3]
  refine genFacts_of ex (X := [(F.cur (F.prod p).1).2.1, (F.cur (F.prod p).2.1).2.1])
    (Y := [(F.cur (F.prod p).2.2).2.1]) (mem_prods (List.mem_range.1 hp)).1 (fun a ha => ?_) (fun a ha => ?_)
    (by simp [szOf, wdim, dimsOf])
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact FO.cur_lt _ hp'.1
    · exact FO.cur_lt _ hp'.2.1
  · rw [List.mem_singleton.1 ha]
    exact FO.cur_lt _ hp'.2.2.1

/-- Every transition generator has the generator facts. -/
theorem genFacts_trans (FO : F.FrameOK d) {g : List ℕ × List ℕ × ℕ} (hg : g ∈ F.transGens) : F.GenFacts ex g := by
  simp only [transGens, List.mem_map] at hg
  obtain ⟨t, ht, rfl⟩ := hg
  rw [bank_trans, List.mem_map] at ht
  obtain ⟨t, ht, rfl⟩ := ht
  have ht' := FO.trans_ok t (List.mem_range.1 ht)
  have e2 : F.bankRoles.cur (F.transRole t).2.1 = F.curRole (F.tr t).2.1 := F.bank_cur ht'.2.1
  have e3 : F.bankRoles.cur (F.transRole t).2.2.1 = F.curRole (F.tr t).2.2 := F.bank_cur ht'.2.2.1
  rw [e2, e3]
  refine genFacts_of ex (X := [(F.tr t).1, (F.cur (F.tr t).2.1).2.1]) (Y := [(F.cur (F.tr t).2.2).2.1, (F.tr t).1])
    (mem_trans (List.mem_range.1 ht)).1 (fun a ha => ?_) (fun a ha => ?_) (by simp [szOf, wdim, dimsOf])
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ht'.1
    · exact FO.cur_lt _ ht'.2.1
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact FO.cur_lt _ ht'.2.2.1
    · exact ht'.1

/-- Every cup generator has the generator facts. -/
theorem genFacts_cup {g : List ℕ × List ℕ × ℕ} (hg : g ∈ F.cupGens) : F.GenFacts ex g := by
  simp only [cupGens, List.mem_flatMap, List.mem_map, List.mem_range] at hg
  obtain ⟨x, hx, b, -, rfl⟩ := hg
  rw [F.cupSlot_eq hx b]
  refine genFacts_of ex (X := []) (Y := [(x, b), (x, !b)]) (mem_cup hx b) (fun a ha => absurd ha List.not_mem_nil)
    (fun a ha => ?_) (by simp [szOf, wdim, dimsOf])
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> exact hx

/-- Every block generator has the generator facts. -/
theorem genFacts_blk (FO : F.FrameOK d) {g : List ℕ × List ℕ × ℕ} (hg : g ∈ F.blkGens) : F.GenFacts ex g := by
  simp only [blkGens, List.mem_flatMap, List.mem_map, List.mem_range] at hg
  obtain ⟨c, hc, l, hl, k, hk, rfl⟩ := hg
  have hc' : c ≤ F.nrem := by omega
  have hm := mem_blk (F := F) hc' hl hk
  have hb := FO.bcode_le c hc' l hl k hk
  have h0 : F.cdimF 0 = 1 := rfl
  refine ⟨F.pos_lt' hm, fun c' hc'' => ?_, ?_, ?_⟩
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hc''
    unfold nrem at hc' hl ⊢
    rcases hc'' with rfl | rfl | rfl | rfl <;> omega
  · show (F.parts.shapeWith ex).rows (F.pos (.blk c l k)) = gsz (F.parts.shapeWith ex) [F.bcode c l k, 0]
    rw [F.rows_pos ex hm]
    simp only [szOf, gsz, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, dimC_shape, h0, mul_one]
  · show (F.parts.shapeWith ex).cols (F.pos (.blk c l k)) = gsz (F.parts.shapeWith ex) [c, l + 1]
    rw [F.cols_pos ex hm]
    simp only [szOf, gsz, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, dimC_shape, mul_one]

/-- Every completion generator has the generator facts. -/
theorem genFacts_compl (FO : F.FrameOK d) {g : List ℕ × List ℕ × ℕ} (hg : g ∈ F.complGens) : F.GenFacts ex g := by
  simp only [complGens, List.mem_flatMap, List.mem_map] at hg
  obtain ⟨g', hg', t, ht, rfl⟩ := hg
  obtain ⟨gi, hgi, rfl⟩ := mem_nRoles_gens (F := F) hg'
  obtain ⟨t', ht', rfl⟩ := mem_genRole_terms (F := F) ht
  have hv := (FO.gen_ok gi hgi).2.2.2.2 ((F.gen gi).2.getD t' default)
    (by rw [List.getD_eq_getElem _ _ ht']; exact List.getElem_mem ht')
  rw [termWord_term]
  exact genFacts_of ex (mem_genJ hgi ht') (termW_lt FO (termOK_lt hv).1 (termOK_lt hv).2) (genW_lt FO hgi)
    (by simp only [szOf, termWord_term]; rfl)

/-- **The integer facts of every generator of the whole category.** -/
theorem genFacts_frame (FO : F.FrameOK d) : ∀ g ∈ F.catGens, F.GenFacts ex g := by
  intro g hg
  simp only [catGens, List.mem_append] at hg
  rcases hg with ((((((h | h) | h) | h) | h) | h) | h)
  · exact genFacts_cpn ex FO h
  · exact genFacts_vac ex FO h
  · exact genFacts_prod ex FO h
  · exact genFacts_trans ex FO h
  · exact genFacts_cup ex h
  · exact genFacts_blk ex FO h
  · exact genFacts_compl ex FO h

end Facts

/-! ### The blocks -/

variable (F : CertFrame) in
/-- **The frame fits the decompositions** (Section 42 and Theorem 42.2): at every pair of a code and
a remainder the block
slots hold
the flat reads of native coisometries onto the names of their codes, whose squares sum to the identity. -/
structure BlkFit (Q : RemData E) (K : KindObjs D.residuePalette) (M : SlotName → FM) : Prop where
  blk : ∀ c ≤ F.nrem, ∀ l < F.nrem, ∃ e : ∀ k : Fin (F.bm c l),
      Matrix (wordObj (Q.family K).obj [ELtr.rem (F.bcode c l k)]).X
        (wordObj (Q.family K).obj [ELtr.rem c, ELtr.rem (l + 1)]).X ℂ,
    (∀ k : Fin (F.bm c l), e k ∈ (wordObj (Q.family K).obj [ELtr.rem c, ELtr.rem (l + 1)]).Hom
      (wordObj (Q.family K).obj [ELtr.rem (F.bcode c l k)])) ∧
    ∑ k : Fin (F.bm c l), (e k)ᴴ * e k = 1 ∧
    ∀ k : Fin (F.bm c l),
      M (.blk c l k) = (Q.family K).flat [ELtr.rem c, ELtr.rem (l + 1)] [ELtr.rem (F.bcode c l k)] (e k)

section Blocks

variable {F : CertFrame} (ex : List (List MTok × List MTok)) {M : SlotName → FM} {d : CycCode} {Q : RemData E}
  {K : KindObjs D.residuePalette}

/-- The matrix of a block slot is the flat read of its coisometry. -/
theorem mat_blk (hsz : ∀ r, Q.sz r = F.dims.getD r 0) (BK : F.BlkFit Q K M) {c l k : ℕ} (hc : c ≤ F.nrem)
    (hl : l < F.nrem) (hk : k < F.bm c l) :
    ∃ e : Matrix (wordObj (Q.family K).obj [ELtr.rem (F.bcode c l k)]).X
        (wordObj (Q.family K).obj [ELtr.rem c, ELtr.rem (l + 1)]).X ℂ,
      e ∈ (wordObj (Q.family K).obj [ELtr.rem c, ELtr.rem (l + 1)]).Hom
        (wordObj (Q.family K).obj [ELtr.rem (F.bcode c l k)]) ∧
      (F.parts.shapeWith ex).mat (F.boxA ex M) (F.pos (.blk c l k)) =
        (Q.family K).flat [ELtr.rem c, ELtr.rem (l + 1)] [ELtr.rem (F.bcode c l k)] e := by
  obtain ⟨e, hmem, -, hM⟩ := BK.blk c hc l hl
  have hd : ∀ r, Q.sz r = (F.parts.shapeWith ex).dim r := fun r => by rw [hsz r, dim_shape]
  have hm := mem_blk (F := F) hc hl hk
  refine ⟨e ⟨k, hk⟩, hmem ⟨k, hk⟩, ?_⟩
  rw [mat_boxA, F.mat_pos ex M hm]
  show fbox (F.cdimF (F.bcode c l k)) (F.cdimF c * F.cdimF (l + 1)) (M (.blk c l k)) = _
  rw [hM ⟨k, hk⟩]
  have hb := (Q.family K).boxed_flat [ELtr.rem c, ELtr.rem (l + 1)] [ELtr.rem (F.bcode c l k)] (e ⟨k, hk⟩)
  rw [RemData.eszL_one Q K hd, RemData.eszL_pair Q K hd] at hb
  exact fbox_of_boxed hb

/-- **The decompositions of the shape are blocks of the remainders** (Section 42 and Theorem 42.2). -/
theorem blocksAt_frame (FO : F.FrameOK d) (hsz : ∀ r, Q.sz r = F.dims.getD r 0) (BK : F.BlkFit Q K M) {c l : ℕ}
    (hc : c ≤ F.nrem) (hl : l < F.nrem) : Q.BlocksAt K (F.parts.shapeWith ex) (F.boxA ex M) F.nN c l := by
  obtain ⟨e, hmem, hsum, hM⟩ := BK.blk c hc l hl
  have hd : ∀ r, Q.sz r = (F.parts.shapeWith ex).dim r := fun r => by rw [hsz r, dim_shape]
  refine ⟨F.bm c l, fun k => F.bcode c l k, fun k => F.pos (.blk c l k), e, ?_,
    fun k => FO.bcode_le c hc l hl k k.isLt, hmem, hsum, fun k => ?_, fun k => ?_⟩
  · rw [F.eblk_shape ex hc hl, ← ofFn_eq_map_range]
  · have hm := mem_blk (F := F) hc hl k.isLt
    rw [mat_boxA, F.mat_pos ex M hm]
    show fbox (F.cdimF (F.bcode c l k)) (F.cdimF c * F.cdimF (l + 1)) (M (.blk c l k)) = _
    rw [hM k]
    have hb := (Q.family K).boxed_flat [ELtr.rem c, ELtr.rem (l + 1)] [ELtr.rem (F.bcode c l k)] (e k)
    rw [RemData.eszL_one Q K hd, RemData.eszL_pair Q K hd] at hb
    exact fbox_of_boxed hb
  · have hm := mem_blk (F := F) hc hl k.isLt
    exact ⟨F.rows_pos ex hm, F.cols_pos ex hm⟩

end Blocks

/-! ### The generators are members of the native class -/

section Native

variable {F : CertFrame} (ex : List (List MTok × List MTok)) {M : SlotName → FM} {d : CycCode} {Q : RemData E}
  {K : KindObjs D.residuePalette} {wl : ℕ → Word} {BD : BankDuals E} {vi : ∀ s, TableBank DL DR s → ℕ}
  {ent : EntranceCoupons (I.replayTable FD typing) E.ι block field} {z : ℂ} {vnv : Bool → ℕ → ℕ}
  {vμ : Bool → ℕ → ℂ} {bs : BlockSys Q K F.nN F.nL}
  {gnfd : ℕ → ℕ → DL.Label × DR.Label × (List ℕ → E.K.K) × ℂ}

/-- Letter facts for `nL` letters hold for the number of letter roles. -/
theorem letters_roles (hQ : Q.Letters wl F.nN F.nL) : Q.Letters wl F.nN F.roles.letters.length := by
  rw [length_letters]; exact hQ

/-- **The maps of the coupons are members of the native class** (Lemma 14.20). -/
theorem genN_cpn (Mi : MirrorData D.residuePalette) (FO : F.FrameOK d) (TF : TableFit E wl F) (TM : TableMats E wl M)
    (BF : BankFit E BD wl F vi) (BM : BankMats E BD wl F M) (EF : EntFit ent F wl) (EM : EntMats ent F M z)
    (CF : CpnFit I FD typing ent wl F vi vnv vμ z d) (CM : CpnMats I FD typing ent wl F M vnv vμ)
    (ty : EntranceTyped (I.replayTable FD typing) ent) (hQ : Q.Letters wl F.nN F.nL)
    {g : List ℕ × List ℕ × ℕ} (hg : g ∈ F.cpnGens) :
    (F.parts.shapeWith ex).mat (F.boxA ex M) g.2.2 ∈ ((Q.family K).nc Mi).N (g.1.map ELtr.rem)
      (g.2.1.map ELtr.rem) := by
  have hag := F.agrees_boxA ex F.lay M
  have W := F.wholeFill_frame ex TF TM hag
  have V := F.vacFill_frame ex FO BF BM hag
  have EFill := F.entFill_frame ex TM EF EM FO.xs_lt hag
  have CFill := F.cpnFill_frame ex FO EF EM CF CM hag
  simp only [cpnGens, List.mem_flatMap, List.mem_map] at hg
  obtain ⟨cp, hcp, t, ht, rfl⟩ := hg
  obtain ⟨J, v, hcp2, hv, hJm, hJs, hlet⟩ := mem_cpn_all_slot FO hcp
  obtain ⟨r, P, κ, hw, hl, hty, hnf, hF⟩ := cpnFill_owner EFill CFill ty cp hcp
  have hsize : ∀ t ∈ cp.2.2, t.1 < (F.parts.shapeWith ex).mats.length ∧
      (F.parts.shapeWith ex).rows t.1 = wdim F.roles cp.1 ∧
      (F.parts.shapeWith ex).cols t.1 = wdim F.roles (termWord t) := by
    intro t ht
    rw [hcp2, List.mem_singleton] at ht
    subst ht
    exact ⟨F.pos_lt ex hJm, (F.rows_pos ex hJm).trans (by rw [hJs]), (F.cols_pos ex hJm).trans (by rw [hJs])⟩
  have hmem := Q.mem_nc_nf K Mi (letters_roles hQ) W V ent.fixedOld hw hl hty hnf hF hsize t ht
  rw [hcp2, List.mem_singleton] at ht
  subst ht
  have hX : ∀ a ∈ termWord (F.term J v), a.1 < F.nL := by
    rw [termWord_term]; exact termW_lt FO (termOK_lt hv).1 (termOK_lt hv).2
  show (F.parts.shapeWith ex).mat (F.boxA ex M) (F.term J v).1 ∈ ((Q.family K).nc Mi).N
    ((remCodes F.pRoles (termWord (F.term J v))).map ELtr.rem) ((remCodes F.pRoles cp.1).map ELtr.rem)
  rw [map_rem_remCodes hX, map_rem_remCodes hlet]
  exact hmem

/-- **The vacua of the currents are members of the native class** (Section 14 and Theorem 42.2). -/
theorem genN_vac (Mi : MirrorData D.residuePalette) (FO : F.FrameOK d) (TF : TableFit E wl F) (TM : TableMats E wl M)
    (BF : BankFit E BD wl F vi) (BM : BankMats E BD wl F M) (hQ : Q.Letters wl F.nN F.nL)
    {g : List ℕ × List ℕ × ℕ} (hg : g ∈ F.vacGens) :
    (F.parts.shapeWith ex).mat (F.boxA ex M) g.2.2 ∈ ((Q.family K).nc Mi).N (g.1.map ELtr.rem)
      (g.2.1.map ELtr.rem) := by
  have hag := F.agrees_boxA ex F.lay M
  have W := F.wholeFill_frame ex TF TM hag
  have BFill := F.bankFill_frame ex FO TF TM BF BM hag
  simp only [vacGens, List.mem_map] at hg
  obtain ⟨m, hm, rfl⟩ := hg
  obtain ⟨i, hi, rfl⟩ := mem_bank_curs hm
  have hx := FO.cur_lt i hi
  have hvm := mem_vac (F := F) hi
  have hmem := Q.mem_nc_vac K Mi (letters_roles hQ) W BFill hm (F.pos_lt ex hvm)
    ((F.rows_pos ex hvm).trans (by simp [szOf, wdim, dimsOf, curWord, curRole])) (F.cols_pos ex hvm)
  have hY : ∀ a ∈ curWord (F.curRole i), a.1 < F.nL := fun a ha => by
    rw [List.mem_singleton.1 ha]; exact hx
  show (F.parts.shapeWith ex).mat (F.boxA ex M) (F.curRole i).2.2.1 ∈ ((Q.family K).nc Mi).N
    (([] : List ℕ).map ELtr.rem) ((remCodes F.pRoles (curWord (F.curRole i))).map ELtr.rem)
  rw [map_rem_remCodes hY]
  exact hmem

/-- **The products of the currents are members of the native class** (Section 14). -/
theorem genN_prod (Mi : MirrorData D.residuePalette) (FO : F.FrameOK d) (TF : TableFit E wl F)
    (TM : TableMats E wl M) (BF : BankFit E BD wl F vi) (BM : BankMats E BD wl F M) (hQ : Q.Letters wl F.nN F.nL)
    {g : List ℕ × List ℕ × ℕ} (hg : g ∈ F.prodGens) :
    (F.parts.shapeWith ex).mat (F.boxA ex M) g.2.2 ∈ ((Q.family K).nc Mi).N (g.1.map ELtr.rem)
      (g.2.1.map ELtr.rem) := by
  have hag := F.agrees_boxA ex F.lay M
  have W := F.wholeFill_frame ex TF TM hag
  have BFill := F.bankFill_frame ex FO TF TM BF BM hag
  simp only [prodGens, List.mem_map] at hg
  obtain ⟨p, hp, rfl⟩ := hg
  have hp0 := hp
  rw [bank_prods, List.mem_map] at hp0
  obtain ⟨p', hp', rfl⟩ := hp0
  have hpl := List.mem_range.1 hp'
  obtain ⟨h1, h2, h3, -⟩ := FO.prod_ok p' hpl
  have hm := (mem_prods (F := F) hpl).1
  have e1 : F.bankRoles.cur (F.prodRole p').1 = F.curRole (F.prod p').1 := F.bank_cur h1
  have e2 : F.bankRoles.cur (F.prodRole p').2.1 = F.curRole (F.prod p').2.1 := F.bank_cur h2
  have e3 : F.bankRoles.cur (F.prodRole p').2.2.1 = F.curRole (F.prod p').2.2 := F.bank_cur h3
  have hmem := Q.mem_nc_prod K Mi (letters_roles hQ) W BFill hp (F.pos_lt ex hm)
    ((F.rows_pos ex hm).trans (by rw [e3]; simp [szOf, wdim, dimsOf, curWord, curRole]))
    ((F.cols_pos ex hm).trans (by rw [e1, e2]; simp [szOf, wdim, dimsOf, curWord, curRole]))
  have hX : ∀ a ∈ curWord (F.bankRoles.cur (F.prodRole p').1) ++ curWord (F.bankRoles.cur (F.prodRole p').2.1),
      a.1 < F.nL := by
    rw [e1, e2]
    intro a ha
    simp only [curWord, curRole, List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact FO.cur_lt _ h1
    · exact FO.cur_lt _ h2
  have hY : ∀ a ∈ curWord (F.bankRoles.cur (F.prodRole p').2.2.1), a.1 < F.nL := by
    rw [e3]
    intro a ha
    simp only [curWord, curRole, List.mem_singleton] at ha
    rw [ha]
    exact FO.cur_lt _ h3
  show (F.parts.shapeWith ex).mat (F.boxA ex M) (F.prodRole p').2.2.2.1 ∈ ((Q.family K).nc Mi).N
    ((remCodes F.pRoles (curWord (F.bankRoles.cur (F.prodRole p').1) ++
      curWord (F.bankRoles.cur (F.prodRole p').2.1))).map ELtr.rem)
    ((remCodes F.pRoles (curWord (F.bankRoles.cur (F.prodRole p').2.2.1))).map ELtr.rem)
  rw [map_rem_remCodes hX, map_rem_remCodes hY]
  exact hmem

/-- **The transports of the currents are members of the native class** (Section 14). -/
theorem genN_trans (Mi : MirrorData D.residuePalette) (FO : F.FrameOK d) (TF : TableFit E wl F)
    (TM : TableMats E wl M) (BF : BankFit E BD wl F vi) (BM : BankMats E BD wl F M) (hQ : Q.Letters wl F.nN F.nL)
    {g : List ℕ × List ℕ × ℕ} (hg : g ∈ F.transGens) :
    (F.parts.shapeWith ex).mat (F.boxA ex M) g.2.2 ∈ ((Q.family K).nc Mi).N (g.1.map ELtr.rem)
      (g.2.1.map ELtr.rem) := by
  have hag := F.agrees_boxA ex F.lay M
  have W := F.wholeFill_frame ex TF TM hag
  have BFill := F.bankFill_frame ex FO TF TM BF BM hag
  simp only [transGens, List.mem_map] at hg
  obtain ⟨t, ht, rfl⟩ := hg
  have ht0 := ht
  rw [bank_trans, List.mem_map] at ht0
  obtain ⟨t', ht', rfl⟩ := ht0
  have htl := List.mem_range.1 ht'
  obtain ⟨h1, h2, h3, -⟩ := FO.trans_ok t' htl
  have hm := (mem_trans (F := F) htl).1
  have e2 : F.bankRoles.cur (F.transRole t').2.1 = F.curRole (F.tr t').2.1 := F.bank_cur h2
  have e3 : F.bankRoles.cur (F.transRole t').2.2.1 = F.curRole (F.tr t').2.2 := F.bank_cur h3
  have hmem := Q.mem_nc_trans K Mi (letters_roles hQ) W BFill ht (F.pos_lt ex hm)
    ((F.rows_pos ex hm).trans (by rw [e3]; simp [szOf, wdim, dimsOf, curWord, curRole, transRole]))
    ((F.cols_pos ex hm).trans (by rw [e2]; simp [szOf, wdim, dimsOf, curWord, curRole, transRole]))
  have hX : ∀ a ∈ [(F.transRole t').1] ++ curWord (F.bankRoles.cur (F.transRole t').2.1), a.1 < F.nL := by
    rw [e2]
    intro a ha
    simp only [curWord, curRole, transRole, List.singleton_append, List.mem_cons, List.not_mem_nil,
      or_false] at ha
    rcases ha with rfl | rfl
    · exact h1
    · exact FO.cur_lt _ h2
  have hY : ∀ a ∈ curWord (F.bankRoles.cur (F.transRole t').2.2.1) ++ [(F.transRole t').1], a.1 < F.nL := by
    rw [e3]
    intro a ha
    simp only [curWord, curRole, transRole, List.singleton_append, List.mem_cons, List.not_mem_nil,
      or_false] at ha
    rcases ha with rfl | rfl
    · exact FO.cur_lt _ h3
    · exact h1
  show (F.parts.shapeWith ex).mat (F.boxA ex M) (F.transRole t').2.2.2.1 ∈ ((Q.family K).nc Mi).N
    ((remCodes F.pRoles ([(F.transRole t').1] ++ curWord (F.bankRoles.cur (F.transRole t').2.1))).map ELtr.rem)
    ((remCodes F.pRoles (curWord (F.bankRoles.cur (F.transRole t').2.2.1) ++ [(F.transRole t').1])).map ELtr.rem)
  rw [map_rem_remCodes hX, map_rem_remCodes hY]
  exact hmem

/-- **The cups of the letters are members of the native class** (Lemma 14.20, the coordinate cups). -/
theorem genN_cup (Mi : MirrorData D.residuePalette) (TF : TableFit E wl F) (TM : TableMats E wl M)
    (RM : RoleMats E F wl M) (hQ : Q.Letters wl F.nN F.nL) {g : List ℕ × List ℕ × ℕ} (hg : g ∈ F.cupGens) :
    (F.parts.shapeWith ex).mat (F.boxA ex M) g.2.2 ∈ ((Q.family K).nc Mi).N (g.1.map ELtr.rem)
      (g.2.1.map ELtr.rem) := by
  have hag := F.agrees_boxA ex F.lay M
  have W := F.wholeFill_frame ex TF TM hag
  have OG := F.ogLaws_frame ex RM hag
  simp only [cupGens, List.mem_flatMap, List.mem_map, List.mem_range] at hg
  obtain ⟨x, hx, b, -, rfl⟩ := hg
  have hxr : x < F.roles.letters.length := by rw [length_letters]; exact hx
  have hcm := mem_cup (F := F) hx b
  have hmem := Q.mem_nc_cup K Mi (letters_roles hQ) W hxr b (k := cupSlot F.gRoles (x, b))
    (by rw [F.cupSlot_eq hx b]; exact F.pos_lt ex hcm)
    (by rw [F.cupSlot_eq hx b, F.rows_pos ex hcm]; simp [szOf, wdim, dimsOf])
    (by rw [F.cupSlot_eq hx b, F.cols_pos ex hcm]; rfl) (OG.cup x hxr b).2
  have hY : ∀ a ∈ [(x, b), (x, !b)], a.1 < F.nL := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact hx
  show (F.parts.shapeWith ex).mat (F.boxA ex M) (cupSlot F.gRoles (x, b)) ∈ ((Q.family K).nc Mi).N
    (([] : List ℕ).map ELtr.rem) ((remCodes F.pRoles [(x, b), (x, !b)]).map ELtr.rem)
  rw [map_rem_remCodes hY]
  exact hmem

/-- **The blocks of the decompositions are members of the native class** (Lemma 14.20), with the unit code `0` as their
second output. -/
theorem genN_blk (Mi : MirrorData D.residuePalette) (hsz : ∀ r, Q.sz r = F.dims.getD r 0) (BK : F.BlkFit Q K M)
    {g : List ℕ × List ℕ × ℕ} (hg : g ∈ F.blkGens) :
    (F.parts.shapeWith ex).mat (F.boxA ex M) g.2.2 ∈ ((Q.family K).nc Mi).N (g.1.map ELtr.rem)
      (g.2.1.map ELtr.rem) := by
  simp only [blkGens, List.mem_flatMap, List.mem_map, List.mem_range] at hg
  obtain ⟨c, hc, l, hl, k, hk, rfl⟩ := hg
  obtain ⟨e, hmem, hval⟩ := mat_blk ex hsz BK (by omega : c ≤ F.nrem) hl hk
  have h : (F.parts.shapeWith ex).mat (F.boxA ex M) (F.pos (.blk c l k)) ∈ ((Q.family K).nc Mi).N
      [ELtr.rem c, ELtr.rem (l + 1)] [ELtr.rem (F.bcode c l k)] := by
    rw [hval]
    exact ⟨e, hmem, rfl⟩
  exact ((Q.family K).nc Mi).mem_append_unit_right h

/-- **The maps of the terms of the completion generators are members of the native class**
(Section 42 and Theorem 42.2):
completed
coupons that are actual states, bent onto the dual letters of the currents of their vacua. -/
theorem genN_compl (Mi : MirrorData D.residuePalette) (FO : F.FrameOK d) (TF : TableFit E wl F)
    (TM : TableMats E wl M) (BF : BankFit E BD wl F vi) (BM : BankMats E BD wl F M)
    (CPF : CplFit E wl F bs vi gnfd) (CPM : CplMats E wl F bs M gnfd)
    (hact : ∀ g < F.nG, ∀ t < (F.gen g).2.length, E.ActualState (expandW wl (F.genW g) ++
      [(E.bankN false (gnfd g t).1, false), (E.bankN true (gnfd g t).2.1, false)]) (gnfd g t).2.2.1)
    (hQ : Q.Letters wl F.nN F.nL) {g : List ℕ × List ℕ × ℕ} (hg : g ∈ F.complGens) :
    (F.parts.shapeWith ex).mat (F.boxA ex M) g.2.2 ∈ ((Q.family K).nc Mi).N (g.1.map ELtr.rem)
      (g.2.1.map ELtr.rem) := by
  have hag := F.agrees_boxA ex F.lay M
  have W := F.wholeFill_frame ex TF TM hag
  have V := F.vacFill_frame ex FO BF BM hag
  simp only [complGens, List.mem_flatMap, List.mem_map] at hg
  obtain ⟨g', hg', t, ht, rfl⟩ := hg
  obtain ⟨gi, hgi, rfl⟩ := mem_nRoles_gens (F := F) hg'
  obtain ⟨t', ht', rfl⟩ := mem_genRole_terms (F := F) ht
  have hv := (FO.gen_ok gi hgi).2.2.2.2 ((F.gen gi).2.getD t' default)
    (by rw [List.getD_eq_getElem _ _ ht']; exact List.getElem_mem ht')
  have hP := genW_lt FO hgi
  have hPr : ∀ x ∈ F.genW gi, x.1 < F.roles.letters.length := fun x hx => by rw [length_letters]; exact hP x hx
  have hJm := mem_genJ (F := F) hgi ht'
  have hterm := CPF.terms gi hgi t' ht'
  have hB : (F.term (.genJ gi t') ((F.gen gi).2.getD t' default)).2.1 =
      some (F.vacOfF vi true (gnfd gi t').2.1) := by
    rw [hterm]; rfl
  have hA : (F.term (.genJ gi t') ((F.gen gi).2.getD t' default)).2.2 =
      some (F.vacOfF vi false (gnfd gi t').1) := by
    rw [hterm]; rfl
  have hJ : ∀ i < wdim F.roles (F.genW gi),
      ∀ c < wdim F.roles (termWord (F.term (.genJ gi t') ((F.gen gi).2.getD t' default))),
      (evenAug (F.parts.shapeWith ex) F.lay).mat (F.boxA ex M)
        (F.term (.genJ gi t') ((F.gen gi).2.getD t' default)).1 i c =
        (gnfd gi t').2.2.2 * E.K.complexEmbedding ((gnfd gi t').2.2.1
          (expandI E.dim wl (F.genW gi) (unflat (dimsOf F.roles.dim (F.genW gi)) i) ++
            (expandI E.dim wl (termWord (F.term (.genJ gi t') ((F.gen gi).2.getD t' default)))
              (unflat (dimsOf F.roles.dim (termWord (F.term (.genJ gi t') ((F.gen gi).2.getD t' default)))) c)).reverse)) := by
    intro i hi c hc
    show (evenAug (F.parts.shapeWith ex) F.lay).mat (F.boxA ex M) (F.pos (.genJ gi t')) i c = _
    rw [F.aug_pos_entry ex hag hJm hi hc]
    show M (.genJ gi t') i c = _
    rw [CPM.genJ, genJM, ← termWord_term, roles_dim]
  have hmem := Q.mem_nc_exp K Mi (letters_roles hQ) W V hPr hB hA (hact gi hgi t' ht') hJ (F.pos_lt ex hJm)
    (F.rows_pos ex hJm) (F.cols_pos ex hJm)
  have hX : ∀ a ∈ termWord (F.term (.genJ gi t') ((F.gen gi).2.getD t' default)), a.1 < F.nL := by
    rw [termWord_term]; exact termW_lt FO (termOK_lt hv).1 (termOK_lt hv).2
  show (F.parts.shapeWith ex).mat (F.boxA ex M) (F.term (.genJ gi t') ((F.gen gi).2.getD t' default)).1 ∈
    ((Q.family K).nc Mi).N
      ((remCodes F.pRoles (termWord (F.term (.genJ gi t') ((F.gen gi).2.getD t' default)))).map ELtr.rem)
      ((remCodes F.pRoles (F.genW gi)).map ELtr.rem)
  rw [map_rem_remCodes hX, map_rem_remCodes hP]
  exact hmem

end Native

/-! ### The word laws -/

variable {F : CertFrame} (ex : List (List MTok × List MTok)) {M : SlotName → FM} {d : CycCode} {Q : RemData E}
  {K : KindObjs D.residuePalette} {wl : ℕ → Word} {BD : BankDuals E} {vi : ∀ s, TableBank DL DR s → ℕ}
  {ent : EntranceCoupons (I.replayTable FD typing) E.ι block field} {z : ℂ} {vnv : Bool → ℕ → ℕ}
  {vμ : Bool → ℕ → ℂ} {bs : BlockSys Q K F.nN F.nL}
  {gnfd : ℕ → ℕ → DL.Label × DR.Label × (List ℕ → E.K.K) × ℂ}

/-- **The generators of the whole category are members of the native class** (Lemma 14.20). -/
theorem genN_frame (Mi : MirrorData D.residuePalette) (FO : F.FrameOK d) (TF : TableFit E wl F)
    (TM : TableMats E wl M) (BF : BankFit E BD wl F vi) (BM : BankMats E BD wl F M) (EF : EntFit ent F wl)
    (EM : EntMats ent F M z) (CF : CpnFit I FD typing ent wl F vi vnv vμ z d)
    (CM : CpnMats I FD typing ent wl F M vnv vμ) (ty : EntranceTyped (I.replayTable FD typing) ent)
    (RM : RoleMats E F wl M) (CPF : CplFit E wl F bs vi gnfd) (CPM : CplMats E wl F bs M gnfd)
    (hact : ∀ g < F.nG, ∀ t < (F.gen g).2.length, E.ActualState (expandW wl (F.genW g) ++
      [(E.bankN false (gnfd g t).1, false), (E.bankN true (gnfd g t).2.1, false)]) (gnfd g t).2.2.1)
    (hQ : Q.Letters wl F.nN F.nL) (BK : F.BlkFit Q K M) :
    ∀ g ∈ F.catGens, (F.parts.shapeWith ex).mat (F.boxA ex M) g.2.2 ∈ ((Q.family K).nc Mi).N (g.1.map ELtr.rem)
      (g.2.1.map ELtr.rem) := by
  intro g hg
  simp only [catGens, List.mem_append] at hg
  rcases hg with ((((((h | h) | h) | h) | h) | h) | h)
  · exact genN_cpn ex Mi FO TF TM BF BM EF EM CF CM ty hQ h
  · exact genN_vac ex Mi FO TF TM BF BM hQ h
  · exact genN_prod ex Mi FO TF TM BF BM hQ h
  · exact genN_trans ex Mi FO TF TM BF BM hQ h
  · exact genN_cup ex Mi TF TM RM hQ h
  · exact genN_blk ex Mi CPF.sz BK h
  · exact genN_compl ex Mi FO TF TM BF BM CPF CPM hact hQ h

/-- **The word laws of the certificate at its frame** (Section 42 and Theorem 42.2): with the names
of the remainders, the
blocks of
every pair, and the fills of the table, the banks, the entrance, the coupons, the roles and the completions, whose
completed coupons are actual states. -/
theorem wordLaws_frame (Mi : MirrorData D.residuePalette) (FO : F.FrameOK d) (TF : TableFit E wl F)
    (TM : TableMats E wl M) (BF : BankFit E BD wl F vi) (BM : BankMats E BD wl F M) (EF : EntFit ent F wl)
    (EM : EntMats ent F M z) (CF : CpnFit I FD typing ent wl F vi vnv vμ z d)
    (CM : CpnMats I FD typing ent wl F M vnv vμ) (ty : EntranceTyped (I.replayTable FD typing) ent)
    (RM : RoleMats E F wl M) (CPF : CplFit E wl F bs vi gnfd) (CPM : CplMats E wl F bs M gnfd)
    (hact : ∀ g < F.nG, ∀ t < (F.gen g).2.length, E.ActualState (expandW wl (F.genW g) ++
      [(E.bankN false (gnfd g t).1, false), (E.bankN true (gnfd g t).2.1, false)]) (gnfd g t).2.2.1)
    (hQ : Q.Letters wl F.nN F.nL) (hN : Q.Names F.nN) (BK : F.BlkFit Q K M) :
    WordLaws (F.parts.shapeWith ex) (F.boxA ex M) ((Q.family K).nc Mi) F.nN := by
  have hd : ∀ r, Q.sz r = (F.parts.shapeWith ex).dim r := fun r => by rw [CPF.sz r, dim_shape]
  refine Q.wordLaws_of K Mi hN hd (by rw [nrem_shape, nrem]; omega) (fun c hc l hl => ?_) (fun c l h => ?_)
    (fun g hg c hc => ?_) (fun g hg => (genFacts_frame ex FO g hg).2.2)
    (genN_frame ex Mi FO TF TM BF BM EF EM CF CM ty RM CPF CPM hact hQ BK)
  · rw [nrem_shape] at hc hl
    exact blocksAt_frame ex FO CPF.sz BK hc hl
  · rw [nrem_shape] at h
    exact F.eblk_shape_out ex h
  · rw [nrem_shape]
    exact (genFacts_frame ex FO g hg).2.1 c hc

end CertFrame

end SymPlGH.Decision.Even.Exist
