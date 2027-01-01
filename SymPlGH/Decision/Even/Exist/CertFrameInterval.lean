module

public import SymPlGH.Decision.Even.Exist.CertFrameWord
public import SymPlGH.Decision.Even.Exist.IntervalFill
public import SymPlGH.Decision.Even.Exist.FieldDecoderNative

/-!
# The interval laws of an even certificate at its frame

Section 42 (a tree is a finite plane tree of COPY vertices, strips and decoders) and Theorem 42.2 (every
unmarked tree and its adjoint are native by planarity and actualness of the pieces, so its name test holds;
consequently `T̄_LL` lies in the native span at the neutral left pair and passes the linear test of Theorem 41.3), at
the frame of the certificate, with the kinds the physical sites of the two shores (`siteKinds`).

The blocks of the decompositions sit in old slots (`blockIdx_frame`). Every decoder of the frame is a member of the
native class from its dual letter to the site of its shore (`decN_frame`): the constant decoders of the unit are the
counits of the sites (`RemData.mem_nc_unitDec`), the reader of a current is its passage applied to its vacuum with
the colour joined and the letter bent (`RemData.mem_nc_readerDec`), and the decoder of a vertex coupon is the field
decoder of the replay table when the field decoders are actual (`RemData.mem_nc_fieldDec`). With the word laws, the
names of the remainders and the replica test on the native maps of the mark leg (`ReplicaHeadTail`), the interval laws
hold (`intervalLaws_frame`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert SymPlGH.Decision.Run
open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Decision.Branch SymPlGH.NativeOwner
open SymPlGH.Even.Support SymPlGH.Even.Support.NativeObject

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

variable {F : CertFrame} (ex : List (List MTok × List MTok)) {M : SlotName → FM} {d : CycCode} {Q : RemData E}
  {wl : ℕ → Word} {BD : BankDuals E} {vi : ∀ s, TableBank DL DR s → ℕ}
  {ent : EntranceCoupons (I.replayTable FD typing) E.ι block field} {z : ℂ} {vnv : Bool → ℕ → ℕ}
  {vμ : Bool → ℕ → ℂ}

/-- **The blocks of the decompositions sit in old slots.** -/
theorem blockIdx_frame :
    ∀ c l, ∀ x ∈ (F.parts.shapeWith ex).eblk c l, x.2.2 < (F.parts.shapeWith ex).mats.length := by
  intro c l x hx
  by_cases hin : c ≤ F.nrem ∧ l < F.nrem
  · rw [F.eblk_shape ex hin.1 hin.2, List.mem_map] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    exact F.pos_lt ex (mem_blk hin.1 hin.2 (List.mem_range.1 hk))
  · rw [F.eblk_shape_out ex hin] at hx
    exact absurd hx List.not_mem_nil

/-- **The decoders of the frame are members of the native class** (Theorem 42.2; Theorem 42.1, tests 3–4;
Section 14 and Lemma 14.20): from the dual letter of each decoder to the site of its shore. -/
theorem decN_frame (Mi : MirrorData D.residuePalette) (FO : F.FrameOK d) (TF : TableFit E wl F)
    (TM : TableMats E wl M) (BF : BankFit E BD wl F vi) (BM : BankMats E BD wl F M) (EF : EntFit ent F wl)
    (EM : EntMats ent F M z) (CF : CpnFit I FD typing ent wl F vi vnv vμ z d)
    (CM : CpnMats I FD typing ent wl F M vnv vμ) (hfield : I.FieldDecodersActual FD typing)
    (hQ : Q.Letters wl F.nN F.nL) :
    ∀ Dd ∈ F.roles.decoders, (F.parts.shapeWith ex).mat (F.boxA ex M) Dd.2.2.2 ∈
      ((Q.family (siteKinds DL DR)).nc Mi).N (Dd.2.2.1.map fun a => ELtr.rem (F.pRoles.rem a + 1))
        [ELtr.kind (shoreKind Dd.2.1)] := by
  have hag := F.agrees_boxA ex F.lay M
  have W := F.wholeFill_frame ex TF TM hag
  have BFill := F.bankFill_frame ex FO TF TM BF BM hag
  have CFill := F.cpnFill_frame ex FO EF EM CF CM hag
  have hones : ∀ x < q, (evenAug (F.parts.shapeWith ex) F.lay).mat (F.boxA ex M) (F.pos .ones) x 0 = 1 := by
    intro x hx
    rw [F.aug_pos_entry ex hag mem_ones (by show x < F.q; rw [TF.q_eq]; exact hx) Nat.zero_lt_one]
    show M .ones x 0 = 1
    rw [EM.ones]
  intro Dd hD
  rw [roles_decoders] at hD
  rcases F.mem_decs hD with rfl | rfl | ⟨i, hi, rfl⟩ | ⟨sh, n, hn, rfl⟩
  · exact Q.mem_nc_unitDec Mi _ rfl (F.pos_lt ex mem_ones) ((F.rows_pos ex mem_ones).trans TF.q_eq)
      (F.cols_pos ex mem_ones) hones
  · exact Q.mem_nc_unitDec Mi _ rfl (F.pos_lt ex mem_ones) ((F.rows_pos ex mem_ones).trans TF.q_eq)
      (F.cols_pos ex mem_ones) hones
  · have hx := FO.cur_lt i hi
    have hbc : F.bankRoles.cur i = F.curRole i := F.bank_cur hi
    have hr : (i, 2 + i) ∈ F.bankRoles.readers := by
      rw [bank_readers]; exact List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩
    have hdi : F.roles.decoders.getD (2 + i) default =
        (0, (F.cur i).1, [((F.cur i).2.1.1, !(F.cur i).2.1.2)], F.pos (.rdec i)) := by
      rw [roles_decoders]; exact F.decs_rdec hi
    have hvm := mem_vac (F := F) hi
    have hrm := mem_rdec (F := F) hi
    have h : (F.parts.shapeWith ex).mat (F.boxA ex M) (F.roles.decoders.getD (2 + i) default).2.2.2 ∈
        ((Q.family (siteKinds DL DR)).nc Mi).N
          [ELtr.rem (pieceRem F.nN ((F.bankRoles.cur i).2.1.1, !(F.bankRoles.cur i).2.1.2) + 1)]
          [ELtr.kind (shoreKind (F.bankRoles.cur i).1)] :=
      Q.mem_nc_readerDec Mi (letters_roles hQ) W BFill (r := (i, 2 + i)) hr
        (show i < F.bankRoles.curs.length by rw [length_bank_curs]; exact hi)
        (show (F.bankRoles.cur i).2.2.1 < _ by rw [hbc]; exact F.pos_lt ex hvm)
        (show (F.parts.shapeWith ex).rows (F.bankRoles.cur i).2.2.1 = wdim F.roles (curWord (F.bankRoles.cur i)) by
          rw [hbc]; exact (F.rows_pos ex hvm).trans (by simp [szOf, wdim, dimsOf, curWord, curRole]))
        (show (F.parts.shapeWith ex).cols (F.bankRoles.cur i).2.2.1 = 1 by rw [hbc]; exact F.cols_pos ex hvm)
        (show (F.roles.decoders.getD (2 + i) default).2.2.2 < _ by rw [hdi]; exact F.pos_lt ex hrm)
        (show (F.parts.shapeWith ex).rows (F.roles.decoders.getD (2 + i) default).2.2.2 = q by
          rw [hdi]; exact (F.rows_pos ex hrm).trans TF.q_eq)
        (show (F.parts.shapeWith ex).cols (F.roles.decoders.getD (2 + i) default).2.2.2 =
            F.roles.dim (F.bankRoles.cur i).2.1.1 by
          rw [hdi, hbc]; exact (F.cols_pos ex hrm).trans (by simp [szOf, wdim, dimsOf, curRole]))
    rw [hdi, hbc] at h
    show (F.parts.shapeWith ex).mat (F.boxA ex M) (F.pos (.rdec i)) ∈ ((Q.family (siteKinds DL DR)).nc Mi).N
      ([((F.cur i).2.1.1, !(F.cur i).2.1.2)].map fun a => ELtr.rem (F.pRoles.rem a + 1))
      [ELtr.kind (shoreKind (F.cur i).1)]
    rw [List.map_singleton, F.pRoles_rem hx]
    exact h
  · have hn' : n < (F.cpnRoles.vns sh).length := by rw [length_cpn_vns]; exact hn
    obtain ⟨nv, xz, μ, VF⟩ := CFill.vn sh n hn'
    rw [F.cpn_vn hn] at VF
    have hdec : vnDec F.roles (F.vnCp sh n) = (0, sh, [((F.vn sh n).2.2.1, true)], F.pos (.vdec sh n)) := by
      rw [vnDec, roles_decoders]; exact F.decs_vdec hn
    have hxz : xz = (F.vn sh n).2.2.1 := by
      have h1 := VF.dec.1
      rw [hdec] at h1
      simp only [List.cons.injEq, Prod.mk.injEq, and_true] at h1
      exact h1.symm
    subst hxz
    have hm := (mem_vns (F := F) hn).1
    have h := Q.mem_nc_fieldDec Mi (letters_roles hQ) W hfield VF
      (show (vnDec F.roles (F.vnCp sh n)).2.2.2 < _ by rw [hdec]; exact F.pos_lt ex hm)
      (show (F.parts.shapeWith ex).rows (vnDec F.roles (F.vnCp sh n)).2.2.2 = q by
        rw [hdec]; exact (F.rows_pos ex hm).trans TF.q_eq)
      (show (F.parts.shapeWith ex).cols (vnDec F.roles (F.vnCp sh n)).2.2.2 = F.roles.dim (F.vn sh n).2.2.1 by
        rw [hdec]; exact (F.cols_pos ex hm).trans (by simp [szOf, wdim, dimsOf]))
    rw [hdec] at h
    show (F.parts.shapeWith ex).mat (F.boxA ex M) (F.pos (.vdec sh n)) ∈ ((Q.family (siteKinds DL DR)).nc Mi).N
      ([((F.vn sh n).2.2.1, true)].map fun a => ELtr.rem (F.pRoles.rem a + 1)) [ELtr.kind (shoreKind sh)]
    rw [List.map_singleton, F.pRoles_rem (FO.vn_ok sh n hn).2.2.1]
    exact h

/-- **The interval laws of the certificate at its frame** (Section 42 and Theorem 42.2): with the
kinds the physical sites,
the word
laws of the native class of the remainders, the names of the remainders, the actual field decoders, and the replica
test on the native maps of the mark leg. -/
theorem intervalLaws_frame (Mi : MirrorData D.residuePalette) (FO : F.FrameOK d) (TF : TableFit E wl F)
    (TM : TableMats E wl M) (BF : BankFit E BD wl F vi) (BM : BankMats E BD wl F M) (EF : EntFit ent F wl)
    (EM : EntMats ent F M z) (CF : CpnFit I FD typing ent wl F vi vnv vμ z d)
    (CM : CpnMats I FD typing ent wl F M vnv vμ) (RM : RoleMats E F wl M) (hfield : I.FieldDecodersActual FD typing)
    (hQ : Q.Letters wl F.nN F.nL) (hN : Q.Names F.nN)
    (hw : WordLaws (F.parts.shapeWith ex) (F.boxA ex M) ((Q.family (siteKinds DL DR)).nc Mi) F.nN)
    {hq : F.q₀ ^ 4 = q} (hHT : ReplicaHeadTail DL F.q₀ hq) :
    IntervalLaws (F.parts.shapeWith ex) F.lay (F.boxA ex M) ((Q.family (siteKinds DL DR)).nc Mi) F.nN := by
  have hag := F.agrees_boxA ex F.lay M
  have W := F.wholeFill_frame ex TF TM hag
  have hcore := evenCore_frame ex FO
  simp only [evenCore, Bool.and_eq_true] at hcore
  exact Q.intervalLaws_of Mi (letters_roles hQ) W hN hw (blockIdx_frame ex) (by rw [lay_kinds, TF.q_eq]) F.lay_mk
    (layOK_of hcore.1.1.1.1 hcore.1.1.1.2) (pcOK_frame ex FO) (pcLaws_frame ex TF TM RM hag) F.pRoles_kindR
    (fun x hx b => F.pRoles_rem (by rwa [length_letters] at hx) b)
    (decN_frame ex Mi FO TF TM BF BM EF EM CF CM hfield hQ) hq hHT

end CertFrame

end SymPlGH.Decision.Even.Exist
