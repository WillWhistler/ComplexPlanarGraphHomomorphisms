module

public import SymPlGH.Decision.Even.Exist.CertFrameCpn
public import SymPlGH.Decision.Even.Exist.PieceLayout
public import SymPlGH.Decision.Even.Exist.FieldDecoders

/-!
# The roles of an even certificate at its frame

Theorem 42.1 tests 2–4 and Section 42, at the frame of the certificate: the cup slots
hold the columns `Σ_a e_a ⊗ e_a` (`cupM`), and the piece slots hold the tensors of the physical pieces of their tags
(`pieceM`): the COPY, its unit and counit, the strips (the adjoint passages, bent) and the decoder pieces (the adjoint
decoders). At every assignment agreeing with these slots the laws of the table hold with the squares of every decoder
(`roleLaws_frame`), and so do the laws of the dual and source-1 cubes (`baseLaws_frame`), of the decoders of the unit
(`udecLaws_frame`), of the old generators (`ogLaws_frame`) and of the pieces (`pcLaws_frame`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert SymPlGH.Decision.Run
open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Decision.Branch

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

/-! ### The decoders by name -/

variable (F : CertFrame)

/-- The name of the slot of a decoder. -/
def decName (j : ℕ) : SlotName :=
  if j < 2 then .ones else if j < 2 + F.nC then .rdec (j - 2)
  else if j < 2 + F.nC + F.nV false then .vdec false (j - 2 - F.nC) else .vdec true (j - 2 - F.nC - F.nV false)

variable {F} {d : CycCode}

/-- The slot of decoder `j` is the position of its name, with size `q` by the dimension of its
    word. -/
theorem decName_spec {j : ℕ} (hj : j < F.decs.length) :
    (F.decs.getD j default).2.2.2 = F.pos (F.decName j) ∧ F.decName j ∈ F.slotNames ∧
      (F.szOf (F.decName j)).2 = wdim F.roles (F.decs.getD j default).2.2.1 ∧ (F.szOf (F.decName j)).1 = F.q := by
  rw [length_decs, nDec] at hj
  by_cases h2 : j < 2
  · have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl | rfl
    · exact ⟨rfl, mem_ones, rfl, rfl⟩
    · exact ⟨rfl, mem_ones, rfl, rfl⟩
  · by_cases hC : j < 2 + F.nC
    · obtain ⟨i, rfl⟩ : ∃ i, j = 2 + i := ⟨j - 2, by omega⟩
      have hi : i < F.nC := by omega
      have hn : F.decName (2 + i) = .rdec i := by
        simp only [decName, h2, ↓reduceIte, hC]
        congr 1
        omega
      rw [F.decs_rdec hi, hn]
      exact ⟨rfl, mem_rdec hi, rfl, rfl⟩
    · by_cases hV : j < 2 + F.nC + F.nV false
      · obtain ⟨n, rfl⟩ : ∃ n, j = F.vdecIdx false n := ⟨j - 2 - F.nC, by simp [vdecIdx]; omega⟩
        have hn : n < F.nV false := by simp [vdecIdx] at hV; omega
        have hnm : F.decName (F.vdecIdx false n) = .vdec false n := by
          simp only [decName, h2, ↓reduceIte, hC, hV]
          congr 1
          simp [vdecIdx]
          omega
        rw [F.decs_vdec hn, hnm]
        exact ⟨rfl, (mem_vns hn).1, rfl, rfl⟩
      · obtain ⟨n, rfl⟩ : ∃ n, j = F.vdecIdx true n := ⟨j - 2 - F.nC - F.nV false, by simp [vdecIdx]; omega⟩
        have hn : n < F.nV true := by simp [vdecIdx] at hj; omega
        have hnm : F.decName (F.vdecIdx true n) = .vdec true n := by
          simp only [decName, h2, ↓reduceIte, hC, hV]
          congr 1
          simp [vdecIdx]
          omega
        rw [F.decs_vdec hn, hnm]
        exact ⟨rfl, (mem_vns hn).1, rfl, rfl⟩

/-! ### The cups and the pieces -/

variable (E) (wl : ℕ → Word) (F)

/-- **The cup slot of a letter of dimension `d`**: the column `Σ_a e_a ⊗ e_a`. -/
def cupM (d : ℕ) : FM := fun r _ => if r / d = r % d then 1 else 0

/-- **The tensor of a piece**, by its tag: the COPY, its unit and counit, the adjoint passage bent for a strip, the
adjoint decoder for a decoder piece. -/
def pieceM (M : SlotName → FM) (i : ℕ) : FM :=
  match (F.pRoles.tag i).1 with
  | 0 => fun r p => if r / F.q = p ∧ r % F.q = p then 1 else 0
  | 1 => fun _ _ => 1
  | 2 => fun r p => star (passBlock (passM E wl (F.pRoles.tag i).2.2.1 (F.pRoles.tag i).2.1 (F.pRoles.tag i).2.2.2) q
      (F.dimL (F.pRoles.tag i).2.2.1) p (r / F.dimL (F.pRoles.tag i).2.2.1 % F.q)
      (r / (F.q * F.dimL (F.pRoles.tag i).2.2.1)) (r % F.dimL (F.pRoles.tag i).2.2.1))
  | 3 => fun z p => star (F.fullM M (F.decName (F.pRoles.tag i).2.2.1) p z)
  | _ => fun _ _ => 1

/-- **The matrices of the cups and the pieces.** -/
structure RoleMats (M : SlotName → FM) : Prop where
  cup : ∀ x b, M (.cup x b) = cupM (F.dimL x)
  piece : ∀ i, M (.piece i) = pieceM E F wl M i

variable {E wl F} (ex : List (List MTok × List MTok)) {M : SlotName → FM} {M' : ℕ → FM}

/-- **The laws of the table hold with the squares of every decoder.** -/
theorem roleLaws_frame (FO : F.FrameOK d) (TF : TableFit E wl F) (TM : TableMats E wl M)
    {BD : BankDuals E} {vi : ∀ s, TableBank DL DR s → ℕ} (BF : BankFit E BD wl F vi) (BM : BankMats E BD wl F M)
    {ent : EntranceCoupons (I.replayTable FD typing) E.ι block field} (EF : EntFit ent F wl) {z : ℂ}
    (EM : EntMats ent F M z) {vnv : Bool → ℕ → ℕ} {vμ : Bool → ℕ → ℂ} (CF : CpnFit I FD typing ent wl F vi vnv vμ z d)
    (CM : CpnMats I FD typing ent wl F M vnv vμ) (hag : F.Agrees ex F.lay M M') :
    RoleLaws (F.parts.shapeWith ex) F.lay M' F.roles := by
  have W := F.wholeFill_frame ex TF TM hag
  have EFill := F.entFill_frame ex TM EF EM FO.xs_lt hag
  have CFill := F.cpnFill_frame ex FO EF EM CF CM hag
  have hones : ∀ x < F.lay.P, (evenAug (F.parts.shapeWith ex) F.lay).mat M' (F.pos .ones) x 0 = 1 := by
    intro x hx
    rw [F.aug_pos_entry ex hag mem_ones (by rw [lay_P] at hx; exact hx) Nat.zero_lt_one]
    show M .ones x 0 = 1
    rw [EM.ones]
  refine roleLaws_of_whole E wl W (fun x hx => F.rolePath_eq (by rwa [length_letters] at hx)) (F.had_frame ex TF TM hag)
    (fun f c y x hf hc hy hx => F.cross_frame ex TF TM hag hf hc hy hx)
    (fun f c y x hf hc hy hx => F.sigma_frame ex TF TM hag hf hc hy hx) rfl (fun D' hD => ?_)
  rw [roles_decoders] at hD
  rcases F.mem_decs hD with rfl | rfl | ⟨i, hi, rfl⟩ | ⟨sh, n, hn, rfl⟩
  · exact decoderSquares_unit (F.had_frame ex TF TM hag) rfl hones
  · exact decoderSquares_unit (F.had_frame ex TF TM hag) rfl hones
  · exact F.readerSquares_frame ex FO TF TM BF BM hag hi
  · have h := decoderSquares_vn W EFill CFill sh n (by rw [length_cpn_vns]; exact hn)
    rwa [F.cpn_vn hn, vnDec, roles_decoders, show (F.vnCp sh n).2.1 = F.vdecIdx sh n from rfl, F.decs_vdec hn] at h

/-- **The laws of the dual cubes, the source-1 cubes and the based decoders.** -/
theorem baseLaws_frame (FO : F.FrameOK d) (RL : RoleLaws (F.parts.shapeWith ex) F.lay M' F.roles) :
    BaseLaws (F.parts.shapeWith ex) F.lay F.roles M' :=
  base_one RL (fun x hx => F.rolePath_eq (by rwa [length_letters] at hx))
    (fun D' hD a ha => by rw [length_letters]; exact decs_letters FO hD a ha)

/-- **The decoders of the unit are the columns of ones.** -/
theorem udecLaws_frame {ent : EntranceCoupons (I.replayTable FD typing) E.ι block field} {z : ℂ}
    (EM : EntMats ent F M z) (hag : F.Agrees ex F.lay M M') :
    UDecLaws (F.parts.shapeWith ex) F.lay F.roles udecRoles M' where
  mem := fun sh => by
    rw [udec_eq, roles_decoders]
    cases sh <;> simp [decs]
  shore := fun sh => by rw [udec_eq]
  word := fun sh => by rw [udec_eq]
  const := fun sh x hx => by
    rw [udec_eq, F.aug_pos_entry ex hag mem_ones (by rw [lay_P] at hx; exact hx) Nat.zero_lt_one]
    show M .ones x 0 = 1
    rw [EM.ones]

/-- **The old maps are listed generators and the cups are the columns of the identity.** -/
theorem ogLaws_frame (RM : RoleMats E F wl M) (hag : F.Agrees ex F.lay M M') :
    OGLaws (F.parts.shapeWith ex) F.lay F.roles F.pRoles F.bankRoles F.cpnRoles F.gRoles M' where
  cpn := fun cp hcp t ht => by
    rw [catGens_shape]
    exact mem_catGens_cpn (List.mem_flatMap.2 ⟨cp, hcp, List.mem_map.2 ⟨t, ht, rfl⟩⟩)
  vac := fun m hm => by rw [catGens_shape]; exact mem_catGens_vac (List.mem_map.2 ⟨m, hm, rfl⟩)
  prod := fun p hp => by rw [catGens_shape]; exact mem_catGens_prod (List.mem_map.2 ⟨p, hp, rfl⟩)
  trans := fun t ht => by rw [catGens_shape]; exact mem_catGens_trans (List.mem_map.2 ⟨t, ht, rfl⟩)
  cup := fun x hx b => by
    rw [length_letters] at hx
    refine ⟨by rw [catGens_shape]; exact mem_catGens_cup (List.mem_flatMap.2 ⟨x, List.mem_range.2 hx,
      List.mem_map.2 ⟨b, by cases b <;> simp, rfl⟩⟩), fun a ha a' ha' => ?_⟩
    have hd : F.roles.dim x = F.dimL x := by rw [roles_dim]
    rw [hd] at ha ha' ⊢
    rw [F.cupSlot_eq hx b, F.aug_pos_entry ex hag (mem_cup hx b) (by
      show a * F.dimL x + a' < F.roles.dim x * F.roles.dim x
      rw [hd]; nlinarith) Nat.zero_lt_one]
    show M (.cup x b) _ 0 = _
    rw [RM.cup, cupM]
    have hpos : 0 < F.dimL x := by omega
    rw [Nat.add_comm (a * F.dimL x), Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt ha', zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha']

/-- The piece matrix read at the frame is the boxed piece matrix. -/
theorem pcT_frame (RM : RoleMats E F wl M) (hag : F.Agrees ex F.lay M M') {i : ℕ} (hi : i < F.nTag) :
    pcT (F.parts.shapeWith ex) F.lay M' i =
      fbox (tagSize F.lay F.roles (F.pRoles.tag i)).1 (tagSize F.lay F.roles (F.pRoles.tag i)).2
        (pieceM E F wl M i) := by
  show (evenAug (F.parts.shapeWith ex) F.lay).mat M' (pslot (F.lay.pieces.getD i default)) = _
  rw [lay_pieces, F.pieces_getD hi]
  show (evenAug (F.parts.shapeWith ex) F.lay).mat M' (F.pos (.piece i)) = _
  rw [F.aug_pos ex hag (mem_piece hi)]
  show fbox _ _ (M (.piece i)) = _
  rw [RM.piece]
  rfl

/-- Inside its box, `fbox r c G` agrees with `G`. -/
theorem fbox_in {r c : ℕ} {G : FM} {i j : ℕ} (hi : i < r) (hj : j < c) : fbox r c G i j = G i j := by
  simp [fbox, hi, hj]

/-- **The laws of the pieces.** -/
theorem pcLaws_frame (TF : TableFit E wl F) (TM : TableMats E wl M) (RM : RoleMats E F wl M)
    (hag : F.Agrees ex F.lay M M') : PcLaws (F.parts.shapeWith ex) F.lay F.roles F.pRoles M' := by
  have hP : pieceRoles F.nN F.roles.letters.length F.roles.decoders = F.pRoles := by rw [length_letters]; rfl
  have hq := TF.q_eq
  have hlen : F.lay.pieces.length = F.nTag := by rw [lay_pieces, length_pieces]
  have h := pcLaws_of_pieces (s := F.parts.shapeWith ex) (lay := F.lay) (A := M') (R := F.roles) F.nN
    ⟨by rw [lay_kinds]; simp, F.lay_kd_one.trans F.lay_P.symm⟩ (fun x hx b => by
      rw [length_letters] at hx
      rw [nrem_shape, dim_shape, F.dims_letter hx b, F.roles_dim_of_lt hx]
      exact ⟨pieceRem_lt hx b, rfl⟩)
    (by rw [hlen, length_letters, show F.roles.decoders = F.decs from rfl, length_tags]) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hP] at h; exact h
  · intro i hi
    rw [hP, lay_pieces, F.pieces_getD (by rw [hlen] at hi; exact hi), pieceShape_lay]
  · intro i hi h0 c₁ hc₁ c₂ hc₂ p hp
    rw [hP] at h0
    rw [hlen] at hi
    rw [lay_P] at hc₁ hc₂ hp
    rw [lay_P, F.pcT_frame ex RM hag hi]
    have hz : tagSize F.lay F.roles (F.pRoles.tag i) = (F.q * F.q, F.q) := by simp only [tagSize, h0, lay_P]
    rw [hz, fbox_in (by nlinarith) hp]
    simp only [pieceM, h0]
    have hpos : 0 < F.q := by omega
    rw [Nat.add_comm (c₁ * F.q), Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hc₂, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc₂]
  · intro i hi h0 p hp
    rw [hP] at h0
    rw [hlen] at hi
    rw [lay_P] at hp
    rw [F.pcT_frame ex RM hag hi]
    have hz : tagSize F.lay F.roles (F.pRoles.tag i) = (1, F.q) := by simp only [tagSize, h0, lay_P]
    rw [hz, fbox_in Nat.zero_lt_one hp]
    simp only [pieceM, h0]
  · intro i hi h2
    rw [hP] at h2 ⊢
    rw [hlen] at hi
    have hx : (F.pRoles.tag i).2.2.1 < F.nL := by
      rcases mem_pieceTags (tag_mem hi) with ⟨h0 | h0 | h0, -⟩ | ⟨-, hx⟩ | ⟨h3', -, -⟩
      all_goals first | exact hx | omega
    refine ⟨by rw [length_letters]; exact hx, fun a ha l hl c hc p hp => ?_⟩
    rw [F.roles_dim_of_lt hx] at ha hc ⊢
    rw [lay_P] at hl hp ⊢
    rw [F.pcT_frame ex RM hag hi]
    have hz : tagSize F.lay F.roles (F.pRoles.tag i) =
        (F.ldim (F.pRoles.tag i).2.2.1 * F.q * F.ldim (F.pRoles.tag i).2.2.1, F.q) := by
      simp only [tagSize, h2, lay_P, F.roles_dim_of_lt hx]
    have hd : 0 < F.ldim (F.pRoles.tag i).2.2.1 := by omega
    have hr : a * F.q * F.ldim (F.pRoles.tag i).2.2.1 + l * F.ldim (F.pRoles.tag i).2.2.1 + c <
        F.ldim (F.pRoles.tag i).2.2.1 * F.q * F.ldim (F.pRoles.tag i).2.2.1 := by
      have : a * F.q + l < F.ldim (F.pRoles.tag i).2.2.1 * F.q := by nlinarith
      nlinarith
    rw [hz, fbox_in hr hp]
    simp only [pieceM, h2]
    rw [show (F.pRoles.tag i).2.2.1 = ((F.pRoles.tag i).2.2.1, (F.pRoles.tag i).2.2.2).1 from rfl,
      F.passR_frame ex TF TM hag hx, F.dimL_of_lt hx]
    have hpos : 0 < F.q := by omega
    have e1 : (a * F.q * F.ldim (F.pRoles.tag i).2.2.1 + l * F.ldim (F.pRoles.tag i).2.2.1 + c) %
        F.ldim (F.pRoles.tag i).2.2.1 = c := by
      rw [show a * F.q * F.ldim (F.pRoles.tag i).2.2.1 + l * F.ldim (F.pRoles.tag i).2.2.1 + c =
        c + (a * F.q + l) * F.ldim (F.pRoles.tag i).2.2.1 by ring, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
    have e2 : (a * F.q * F.ldim (F.pRoles.tag i).2.2.1 + l * F.ldim (F.pRoles.tag i).2.2.1 + c) /
        F.ldim (F.pRoles.tag i).2.2.1 = a * F.q + l := by
      rw [show a * F.q * F.ldim (F.pRoles.tag i).2.2.1 + l * F.ldim (F.pRoles.tag i).2.2.1 + c =
        c + (a * F.q + l) * F.ldim (F.pRoles.tag i).2.2.1 by ring, Nat.add_mul_div_right _ _ hd,
        Nat.div_eq_of_lt hc, zero_add]
    have e3 : (a * F.q * F.ldim (F.pRoles.tag i).2.2.1 + l * F.ldim (F.pRoles.tag i).2.2.1 + c) /
        (F.q * F.ldim (F.pRoles.tag i).2.2.1) = a := by
      rw [show a * F.q * F.ldim (F.pRoles.tag i).2.2.1 + l * F.ldim (F.pRoles.tag i).2.2.1 + c =
        (l * F.ldim (F.pRoles.tag i).2.2.1 + c) + a * (F.q * F.ldim (F.pRoles.tag i).2.2.1) by ring,
        Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by nlinarith), zero_add]
    rw [e1, e2, e3, Nat.add_comm (a * F.q), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]
  · intro i hi h3
    rw [hP] at h3 ⊢
    rw [hlen] at hi
    obtain ⟨hj, hs⟩ : (F.pRoles.tag i).2.2.1 < F.decs.length ∧
        (F.pRoles.tag i).2.1 = (F.decs.getD (F.pRoles.tag i).2.2.1 default).2.1 := by
      rcases mem_pieceTags (tag_mem hi) with ⟨h0 | h0 | h0, -⟩ | ⟨h2', -⟩ | ⟨-, hj, hs⟩
      all_goals first | exact ⟨hj, hs⟩ | omega
    obtain ⟨e1, hm, e2, e3⟩ := decName_spec (F := F) hj
    refine ⟨by rw [roles_decoders]; exact hj, by rw [roles_decoders]; exact hs.symm, fun z hz p hp => ?_⟩
    rw [lay_P] at hp
    rw [F.pcT_frame ex RM hag hi]
    have hzs : tagSize F.lay F.roles (F.pRoles.tag i) =
        (wdim F.roles (F.decs.getD (F.pRoles.tag i).2.2.1 default).2.2.1, F.q) := by
      simp only [tagSize, h3, lay_P, roles_decoders]
    rw [roles_decoders] at hz ⊢
    rw [hzs, fbox_in hz hp, e1, F.aug_pos ex hag hm, fbox_in (by rw [e3]; exact hp) (by rw [e2]; exact hz)]
    simp only [pieceM, h3]
  · intro i hi h4 p hp
    rw [hP] at h4
    rw [hlen] at hi
    rw [lay_P] at hp
    rw [F.pcT_frame ex RM hag hi]
    have hz : tagSize F.lay F.roles (F.pRoles.tag i) = (F.q, 1) := by simp only [tagSize, h4, lay_P]
    rw [hz, fbox_in hp Nat.zero_lt_one]
    simp only [pieceM, h4]

end CertFrame

end SymPlGH.Decision.Even.Exist
