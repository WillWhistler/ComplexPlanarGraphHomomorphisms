module

public import SymPlGH.Decision.Even.Exist.CertFrameInterval
public import SymPlGH.Decision.Even.Exist.Assembly

/-!
# An even certificate from its frame

The existence half of Theorem 42.2, in which the actual tree spaces supply the lists of the sentence, at the
frame of the certificate. The matrices of the certificate are the slots of the frame cut to their sizes (`boxA`):

* the literal slots hold their literals, the unit columns and the identities of the actions (`lits_boxA`, with
  `lnum_idLit`), and the reference is `ℂ` (`scalarRef_boxA`);
* at every assignment agreeing with the slots on the old slots the laws of the roles hold (`rolesLaws_frame`): the
  table with the squares of every decoder, the entrance with the laws of `ζ`, the coupons, the dual and source-1 cubes,
  the banks, the decoders of the unit, the pieces, the old generators and the completions, each read through the
  headers of the shape;
* the word laws and the interval laws hold (`wordLaws_frame`, `intervalLaws_frame`).

So the shape of the parts of the frame passes the even checks with the further identities `moreQ`, and its augmented
sentence holds (`evenValid_frame`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert SymPlGH.Decision.Run
open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Decision.Branch SymPlGH.NativeOwner
open SymPlGH.Even.Support SymPlGH.Even.Support.NativeObject

/-- The literal entries of the identity of size `n` are its entries. -/
theorem lnum_idLit {n i j : ℕ} (hi : i < n) (hj : j < n) (L : List ℝ) :
    NumC.Good (SymPlGH.Decision.RealTest.envOf L) (Shape.lnum (idLit n) i j) ∧
      fid n i j = NumC.val (SymPlGH.Decision.RealTest.envOf L) (Shape.lnum (idLit n) i j) := by
  simp only [Shape.lnum, idLit, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    List.getElem?_range hj, Option.map_some, Option.getD_some, fid]
  by_cases hij : i = j
  · subst hij
    simp [NumC.Good, NumC.val, CP.eval_int, hi]
  · simp [hij, NumC.Good, NumC.val, CP.eval_int]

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

/-! ### The literal slots and the reference -/

section Lits

variable (F : CertFrame) (ex : List (List MTok × List MTok))

/-- Slot `k` of a frame has the sizes and literal of its name and its full matrix. -/
theorem slots_getD (M : SlotName → FM) {k : ℕ} (hk : k < F.slotNames.length) :
    (F.slots M).getD k default = ⟨(F.szOf (F.slotNames.getD k default)).1, (F.szOf (F.slotNames.getD k default)).2,
      F.litN (F.slotNames.getD k default), F.fullM M (F.slotNames.getD k default)⟩ := by
  rw [slots, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getD_eq_getElem _ _ hk]

variable {F}

/-- A named literal is a unit column literal or an identity literal of an action. -/
theorem litN_some {n : SlotName} {lit : List (List NumC)} (h : F.litN n = some lit) :
    (∃ d a, n = .unit d a ∧ lit = unitLit d a) ∨ ∃ c, n = .act c ∧ lit = idLit (F.cdimF c) := by
  cases n with
  | unit d a => exact .inl ⟨d, a, rfl, (Option.some.inj h).symm⟩
  | act c => exact .inr ⟨c, rfl, (Option.some.inj h).symm⟩
  | _ => simp [litN] at h

variable (F)

/-- **The literal slots hold their literals**: the unit columns and the identities of the actions. -/
theorem lits_boxA (L : List ℝ) (M : SlotName → FM) : (F.parts.shapeWith ex).Lits L (F.boxA ex M) := by
  intro k lit hlit i hi j hj
  by_cases hk : k < F.slotNames.length
  · have hs := F.slots_getD M hk
    have hlit' : F.litN (F.slotNames.getD k default) = some lit := by
      rw [← hlit, litOf_slot (F.mats_parts' M) ex k, hs]
    have hr : (F.parts.shapeWith ex).rows k = (F.szOf (F.slotNames.getD k default)).1 := by
      rw [rows_slot (F.mats_parts' M) ex k, hs]
    have hc : (F.parts.shapeWith ex).cols k = (F.szOf (F.slotNames.getD k default)).2 := by
      rw [cols_slot (F.mats_parts' M) ex k, hs]
    have hA : F.boxA ex M k = fbox (F.szOf (F.slotNames.getD k default)).1 (F.szOf (F.slotNames.getD k default)).2
        (F.fullM M (F.slotNames.getD k default)) := by
      rw [boxA, mat_slot (F.mats_parts' M) ex k, hs]
    rw [hr] at hi
    rw [hc] at hj
    rw [hA]
    rcases litN_some hlit' with ⟨d', a, hn, rfl⟩ | ⟨c', hn, rfl⟩
    · rw [hn] at hi hj ⊢
      have hi' : i < d' := hi
      have hj0 : j = 0 := by
        have : j < 1 := hj
        omega
      subst hj0
      show NumC.Good _ (Shape.lnum (unitLit d' a) i 0) ∧
        fbox d' 1 (unitCol d' a) i 0 = NumC.val _ (Shape.lnum (unitLit d' a) i 0)
      rw [fbox_in hi' Nat.zero_lt_one]
      exact lnum_unitLit hi' L
    · rw [hn] at hi hj ⊢
      have hi' : i < F.cdimF c' := hi
      have hj' : j < F.cdimF c' := hj
      show NumC.Good _ (Shape.lnum (idLit (F.cdimF c')) i j) ∧
        fbox (F.cdimF c') (F.cdimF c') (fid (F.cdimF c')) i j = NumC.val _ (Shape.lnum (idLit (F.cdimF c')) i j)
      rw [fbox_in hi' hj']
      exact lnum_idLit hi' hj' L
  · exfalso
    have h0 : (F.parts.shapeWith ex).litOf k = none := by
      rw [litOf_slot (F.mats_parts' M) ex k, List.getD_eq_default _ _ (by rw [length_slots]; omega)]
      rfl
    rw [h0] at hlit
    cases hlit

/-- **The reference of the certificate is `ℂ`**: the action slots hold the identities. -/
theorem scalarRef_boxA (M : SlotName → FM) : ScalarRef (F.parts.shapeWith ex) (F.boxA ex M) where
  kdim := F.kdim_shape ex
  actL c := by
    by_cases hc : c ≤ F.dims.length
    · rw [F.actLIdx_shape ex hc, mat_boxA, F.mat_pos ex M (mem_act hc), cdim_shape]
      show fbox (F.cdimF c) (F.cdimF c) (fbox (F.cdimF c) (F.cdimF c) (fid (F.cdimF c))) = fid (F.cdimF c)
      rw [fbox_of_boxed (boxed_fid _), fbox_of_boxed (boxed_fid _)]
    · have h0 : (F.parts.shapeWith ex).cdim c = 0 := by
        rw [cdim_shape, cdimF, ite_eq_right (by omega : c ≠ 0)]
        exact List.getD_eq_default _ _ (by omega)
      rw [h0, fbox_zero_zero]
  actR c := by
    by_cases hc : c ≤ F.dims.length
    · rw [F.actRIdx_shape ex hc, mat_boxA, F.mat_pos ex M (mem_act hc), cdim_shape]
      show fbox (F.cdimF c) (F.cdimF c) (fbox (F.cdimF c) (F.cdimF c) (fid (F.cdimF c))) = fid (F.cdimF c)
      rw [fbox_of_boxed (boxed_fid _), fbox_of_boxed (boxed_fid _)]
    · have h0 : (F.parts.shapeWith ex).cdim c = 0 := by
        rw [cdim_shape, cdimF, ite_eq_right (by omega : c ≠ 0)]
        exact List.getD_eq_default _ _ (by omega)
      rw [h0, fbox_zero_zero]

end Lits

/-! ### The laws of the roles -/

variable (E) (wl : ℕ → Word) (F : CertFrame) (ex : List (List MTok × List MTok)) in
/-- **The values of the completion generators** (Section 42.1, the expansions (C4)): at every generator the sum of the
expansions of its terms is the reading `Γ_e` of its block in the slots. -/
def CplValues (M : SlotName → FM) (gnfd : ℕ → ℕ → DL.Label × DR.Label × (List ℕ → E.K.K) × ℂ) : Prop :=
  ∀ g < F.nG, ∀ b a, Valid F.roles.dim (genOut F.nRoles (F.genRole g)) b →
    Valid F.roles.dim (genIn (F.parts.shapeWith ex) F.pRoles F.nRoles (F.genRole g)) a →
      ((List.range (F.gen g).2.length).map fun t => expTerm E (gnfd g t).1 (gnfd g t).2.1 (gnfd g t).2.2.1
        (gnfd g t).2.2.2 (expandI E.dim wl (F.genW g) (b ++ a.reverse))).sum =
      gammaMat (F.parts.shapeWith ex) F.roles F.pRoles F.lay F.nRoles (slotA (F.slots M)) (F.genRole g)
        (flatOf (dimsOf F.roles.dim (genOut F.nRoles (F.genRole g))) b)
        (flatOf (dimsOf F.roles.dim (genIn (F.parts.shapeWith ex) F.pRoles F.nRoles (F.genRole g))) a)

variable {F : CertFrame} (ex : List (List MTok × List MTok)) {M : SlotName → FM} {d : CycCode} {Q : RemData E}
  {K : KindObjs D.residuePalette} {wl : ℕ → Word} {BD : BankDuals E} {vi : ∀ s, TableBank DL DR s → ℕ}
  {ent : EntranceCoupons (I.replayTable FD typing) E.ι block field} {z : ℂ} {vnv : Bool → ℕ → ℕ}
  {vμ : Bool → ℕ → ℂ} {bs : BlockSys Q K F.nN F.nL}
  {gnfd : ℕ → ℕ → DL.Label × DR.Label × (List ℕ → E.K.K) × ℂ}

/-- **The laws of the roles of the certificate** (Section 42.1, the identities (I1) to (I4)) at every assignment
agreeing with the slots on the old slots, read through the headers of the shape. -/
theorem rolesLaws_frame (Mi : MirrorData D.residuePalette) (FO : F.FrameOK d) (TF : TableFit E wl F)
    (TM : TableMats E wl M) (BF : BankFit E BD wl F vi) (BM : BankMats E BD wl F M) (EF : EntFit ent F wl)
    (EM : EntMats ent F M z) (CF : CpnFit I FD typing ent wl F vi vnv vμ z d)
    (CM : CpnMats I FD typing ent wl F M vnv vμ) (ty : EntranceTyped (I.replayTable FD typing) ent)
    (RM : RoleMats E F wl M) (CPF : CplFit E wl F bs vi gnfd) (CPM : CplMats E wl F bs M gnfd)
    (hval : CplValues E wl F (F.parts.heads ++ ex) M gnfd)
    (hz : ZetaLaws d.1 d.2.2.1 F.q d.2.2.2.1 z (hadM E)) {M' : ℕ → FM}
    (hag : F.Agrees (F.parts.heads ++ ex) F.lay M M') :
    RolesLaws (F.parts.shapeWith (F.parts.heads ++ ex)) F.lay M' d := by
  have W := F.wholeFill_frame _ TF TM hag
  have V := F.vacFill_frame _ FO BF BM hag
  have BFill := F.bankFill_frame _ FO TF TM BF BM hag
  have EFill := F.entFill_frame _ TM EF EM FO.xs_lt hag
  have CFill := F.cpnFill_frame _ FO EF EM CF CM hag
  have RL := roleLaws_frame _ FO TF TM BF BM EF EM CF CM hag
  have BL := baseLaws_frame _ FO RL
  have e1 := F.rolesOf_eq ex
  have e2 := F.entRolesOf_eq ex
  have e3 := F.cpnRolesOf_eq ex
  have e4 := F.bankRolesOf_eq ex
  have e5 := F.udecRolesOf_eq ex
  have e6 := F.pRolesOf_eq ex
  have e7 := F.gRolesOf_eq ex
  have e8 := F.nRolesOf_eq ex
  exact {
    rolesOK := by rw [e1]; exact rolesOK_frame _ FO
    roles := by rw [e1]; exact RL
    entOK := by rw [e1, e2]; exact entOK_frame _ FO
    ent := by rw [e1, e2]; exact entLaws_of_fill W EFill (zeta_frame _ TM EM hag hz)
    trans := by rw [e1, e2]; exact trans_frame _ EM hag
    cpnOK := by rw [e1, e2, e3]; exact cpnOK_frame _ FO
    cpn := by rw [e1, e2, e3]; exact cpnLaws_of_fill W V ty EFill CFill
    baseOK := by rw [e1]; exact baseOK_frame _ FO
    dual := by rw [e1]; exact BL.dualCube
    one := by rw [e1]; exact BL.cubeOne
    blocksGen := blocksGenB_frame _
    bankOK := by rw [e1, e3, e4]; exact band (bankOK_frame _ FO) (vacBankB_frame FO)
    bank := by rw [e1, e4]; exact bankLaws_of_fill W BFill
    udecOK := by rw [e1, e5]; exact udecOK_frame _ FO
    udec := by rw [e1, e5]; exact udecLaws_frame _ EM hag
    pcOK := by rw [e1, e6]; exact pcOK_frame _ FO
    pc := by rw [e1, e6]; exact pcLaws_frame _ TF TM RM hag
    ogOK := by rw [e1, e3, e4, e6, e7]; exact ogOK_frame _
    og := by rw [e1, e3, e4, e6, e7]; exact ogLaws_frame _ RM hag
    complOK := by rw [e1, e4, e6, e8]; exact complOK_frame _ FO CPF CPM (F.agrees_self _ F.lay M)
    compl := by rw [e1, e4, e6, e8]; exact complLaws_frame _ Mi FO TF TM BF BM CPF CPM hval hag }

/-- **An even certificate from its frame** (Theorem 42.2, existence): the shape of the parts of a well-formed frame
passes the even checks with the further identities `moreQ` and its augmented sentence holds, when its slots hold the
table, the banks, the entrance, the coupons, the roles, the completions with their values and actual completed coupons,
and the blocks of every pair, at names of the remainders, with the laws of `ζ`, the actual field decoders and the
replica test on the native maps of the mark leg. -/
theorem evenValid_frame (Mi : MirrorData D.residuePalette) (Lr : List ℝ) {c : SheetCode} (FO : F.FrameOK d)
    (TF : TableFit E wl F) (TM : TableMats E wl M) (BF : BankFit E BD wl F vi) (BM : BankMats E BD wl F M)
    (EF : EntFit ent F wl) (EM : EntMats ent F M z) (CF : CpnFit I FD typing ent wl F vi vnv vμ z d)
    (CM : CpnMats I FD typing ent wl F M vnv vμ) (ty : EntranceTyped (I.replayTable FD typing) ent)
    (RM : RoleMats E F wl M) {bs : BlockSys Q (siteKinds DL DR) F.nN F.nL} (CPF : CplFit E wl F bs vi gnfd)
    (CPM : CplMats E wl F bs M gnfd)
    (hact : ∀ g < F.nG, ∀ t < (F.gen g).2.length, E.ActualState (expandW wl (F.genW g) ++
      [(E.bankN false (gnfd g t).1, false), (E.bankN true (gnfd g t).2.1, false)]) (gnfd g t).2.2.1)
    (hval : CplValues E wl F (F.parts.heads ++ moreQ c (some d) F.parts.shape₀ F.parts.lay) M gnfd)
    (hz : ZetaLaws d.1 d.2.2.1 F.q d.2.2.2.1 z (hadM E)) (hfield : I.FieldDecodersActual FD typing)
    (hQ : Q.Letters wl F.nN F.nL) (hN : Q.Names F.nN) (BK : F.BlkFit Q (siteKinds DL DR) M)
    {hq : F.q₀ ^ 4 = q} (hHT : ReplicaHeadTail DL F.q₀ hq) :
    evenValid moreQ c (some d) (F.parts.shape moreQ c (some d)) = true ∧
      ((evenAug (F.parts.shape moreQ c (some d)) (layOf (F.parts.shape moreQ c (some d)))).compileV []).Holds
        (SymPlGH.Decision.RealTest.envOf Lr) := by
  have hw := wordLaws_frame (F.parts.heads ++ moreQ c (some d) F.parts.shape₀ F.parts.lay) Mi FO TF TM BF BM EF EM
    CF CM ty RM CPF CPM hact hQ hN BK
  have hI := intervalLaws_frame (F.parts.heads ++ moreQ c (some d) F.parts.shape₀ F.parts.lay) Mi FO TF TM BF BM EF EM
    CF CM RM hfield hQ hN hw hHT
  refine F.parts.evenValid_holds (A := F.boxA (F.parts.heads ++ moreQ c (some d) F.parts.shape₀ F.parts.lay) M)
    (le_of_eq F.length_hdr.symm) (evenCore_frame F.parts.heads FO) (cycB_frame FO)
    (F.boxed_boxA _ M) (F.lits_boxA _ Lr M) hI hw (fun g hg => (genFacts_frame [] FO g hg).1) (F.scalarRef_boxA _ M)
    (fun c' hc' => ⟨lt_of_eq_of_lt (F.actLIdx_shape _ hc') (F.pos_lt' (mem_act hc')),
      lt_of_eq_of_lt (F.actRIdx_shape _ hc') (F.pos_lt' (mem_act hc'))⟩) ?_
  intro M' hag' _
  exact rolesLaws_frame _ Mi FO TF TM BF BM EF EM CF CM ty RM CPF CPM hval hz
    (fun k hk => (hag' k hk).trans (F.mat_boxA _ M k))

/-- **The witness of the certificate of a frame** (Theorem 42.2, existence): under the hypotheses of
`evenValid_frame`, the shape passes the even checks, its layout is that of the parts, and its augmented sentence has a
witness at the filled slot matrices, with lists in the native spaces `WN` of the native class `nc` of the remainders. -/
theorem evenValid_frame_witness (Mi : MirrorData D.residuePalette) (Lr : List ℝ) {c : SheetCode}
    (FO : F.FrameOK d)
    (TF : TableFit E wl F) (TM : TableMats E wl M) (BF : BankFit E BD wl F vi) (BM : BankMats E BD wl F M)
    (EF : EntFit ent F wl) (EM : EntMats ent F M z) (CF : CpnFit I FD typing ent wl F vi vnv vμ z d)
    (CM : CpnMats I FD typing ent wl F M vnv vμ) (ty : EntranceTyped (I.replayTable FD typing) ent)
    (RM : RoleMats E F wl M) {bs : BlockSys Q (siteKinds DL DR) F.nN F.nL} (CPF : CplFit E wl F bs vi gnfd)
    (CPM : CplMats E wl F bs M gnfd)
    (hact : ∀ g < F.nG, ∀ t < (F.gen g).2.length, E.ActualState (expandW wl (F.genW g) ++
      [(E.bankN false (gnfd g t).1, false), (E.bankN true (gnfd g t).2.1, false)]) (gnfd g t).2.2.1)
    (hval : CplValues E wl F (F.parts.heads ++ moreQ c (some d) F.parts.shape₀ F.parts.lay) M gnfd)
    (hz : ZetaLaws d.1 d.2.2.1 F.q d.2.2.2.1 z (hadM E)) (hfield : I.FieldDecodersActual FD typing)
    (hQ : Q.Letters wl F.nN F.nL) (hN : Q.Names F.nN) (BK : F.BlkFit Q (siteKinds DL DR) M)
    {hq : F.q₀ ^ 4 = q} (hHT : ReplicaHeadTail DL F.q₀ hq) :
    evenValid moreQ c (some d) (F.parts.shape moreQ c (some d)) = true ∧
      layOf (F.parts.shape moreQ c (some d)) = F.parts.lay ∧
      EvenWitness (F.parts.shape moreQ c (some d)) F.parts.lay Lr
        (F.boxA (F.parts.heads ++ moreQ c (some d) F.parts.shape₀ F.parts.lay) M)
        ((Q.family (siteKinds DL DR)).nc Mi) F.nN := by
  have hw := wordLaws_frame (F.parts.heads ++ moreQ c (some d) F.parts.shape₀ F.parts.lay) Mi FO TF TM BF BM EF EM
    CF CM ty RM CPF CPM hact hQ hN BK
  have hI := intervalLaws_frame (F.parts.heads ++ moreQ c (some d) F.parts.shape₀ F.parts.lay) Mi FO TF TM BF BM EF EM
    CF CM RM hfield hQ hN hw hHT
  have hroles : ∀ M' : ℕ → FM, (∀ k < F.parts.mats.length,
      (evenAug (F.parts.shape moreQ c (some d)) F.parts.lay).mat M' k =
        (F.parts.shape moreQ c (some d)).mat (F.boxA (F.parts.heads ++ moreQ c (some d) F.parts.shape₀ F.parts.lay) M)
          k) →
      (evenAug (F.parts.shape moreQ c (some d)) F.parts.lay).Lits Lr M' →
      RolesLaws (F.parts.shape moreQ c (some d)) F.parts.lay M' d := by
    intro M' hag' _
    exact rolesLaws_frame _ Mi FO TF TM BF BM EF EM CF CM ty RM CPF CPM hval hz
      (fun k hk => (hag' k hk).trans (F.mat_boxA _ M k))
  have hact' : ∀ c' ≤ F.parts.dims.length, (F.parts.shape moreQ c (some d)).actLIdx c' 0 < F.parts.mats.length ∧
      (F.parts.shape moreQ c (some d)).actRIdx c' 0 < F.parts.mats.length := fun c' hc' =>
    ⟨lt_of_eq_of_lt (F.actLIdx_shape _ hc') (F.pos_lt' (mem_act hc')),
      lt_of_eq_of_lt (F.actRIdx_shape _ hc') (F.pos_lt' (mem_act hc'))⟩
  have h1 := F.parts.evenValid_holds (A := F.boxA (F.parts.heads ++ moreQ c (some d) F.parts.shape₀ F.parts.lay) M)
    (le_of_eq F.length_hdr.symm) (evenCore_frame F.parts.heads FO) (cycB_frame FO)
    (F.boxed_boxA _ M) (F.lits_boxA _ Lr M) hI hw (fun g hg => (genFacts_frame [] FO g hg).1) (F.scalarRef_boxA _ M)
    hact' hroles
  have h2 := F.parts.evenValid_witness (A := F.boxA (F.parts.heads ++ moreQ c (some d) F.parts.shape₀ F.parts.lay) M)
    (le_of_eq F.length_hdr.symm) (evenCore_frame F.parts.heads FO) (cycB_frame FO)
    (F.boxed_boxA _ M) (F.lits_boxA _ Lr M) hI hw (fun g hg => (genFacts_frame [] FO g hg).1) (F.scalarRef_boxA _ M)
    hact' hroles
  exact ⟨h1.1, h2⟩

/-- **The root of unity of the certificate of a frame** is the value `z` of its entrance: at every filling of the
lists of the augmented shape, the entry of the slot of `ζ` is `z`. -/
theorem zslot_frame {c : SheetCode} (EM : EntMats ent F M z) (v : Key → ℕ → FM) (a : ℕ → ℕ → ℂ) :
    (evenAug (F.parts.shape moreQ c (some d)) F.parts.lay).mat
        (fillA (F.parts.shape moreQ c (some d)) F.parts.lay
          (F.boxA (F.parts.heads ++ moreQ c (some d) F.parts.shape₀ F.parts.lay) M) v a)
        (entRolesOf (F.parts.shape moreQ c (some d))).zslot 0 0 = z := by
  have hag : F.Agrees (F.parts.heads ++ moreQ c (some d) F.parts.shape₀ F.parts.lay) F.parts.lay M
      (fillA (F.parts.shape moreQ c (some d)) F.parts.lay
        (F.boxA (F.parts.heads ++ moreQ c (some d) F.parts.shape₀ F.parts.lay) M) v a) :=
    fun k hk => (aug_mat_fill_old hk).trans (F.mat_boxA _ M k)
  have he : entRolesOf (F.parts.shape moreQ c (some d)) = F.entRoles := F.entRolesOf_eq _
  rw [he, ent_zslot]
  refine (F.aug_pos_entry _ hag mem_zeta Nat.zero_lt_one Nat.zero_lt_one).trans ?_
  show M .zeta 0 0 = z
  rw [EM.zeta]

end CertFrame

end SymPlGH.Decision.Even.Exist
