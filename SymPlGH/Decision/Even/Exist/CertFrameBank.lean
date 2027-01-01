module

public import SymPlGH.Decision.Even.Exist.CertFrameTable
public import SymPlGH.Decision.Even.Exist.CertFrameOK
public import SymPlGH.Decision.Even.Exist.BankFill
public import SymPlGH.Decision.Even.Exist.CouponNF

/-!
# The banks of an even certificate at its frame

Theorem 42.1, test 4, which uses Lemma 14.20 and Section 14 with `L = 1_N`, at the frame of the
certificate. Every current of the frame is a whole letter of one
letter of a bank, in one orientation; the vacuum slots hold the vacua of the currents (`vacM`), the product slots the
products of the oriented currents and their adjoints (`prodM`), the transport slots the transports through the words
of the letters and their adjoints (`transM`), the reader slots the rows of the diagonal readers (`rdecM`), and the
constant slot holds one. At every assignment agreeing with these slots the banks are filled (`bankFill_frame`), the
vacuum columns of the flagged currents are the conjugate canonical vacua (`vacFill_frame`), and the decoders of the
readers have their squares (`readerSquares_frame`).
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

namespace CertFrame

variable (E : EvenTableLetters D DL DR C) (BD : BankDuals E) (wl : ℕ → Word) (F : CertFrame)

/-- The adjoint of a matrix. -/
def adjM (G : FM) : FM := fun r c => star (G c r)

/-- **The vacuum slot of a current**: the vacuum of its oriented letter. -/
def vacM (i : ℕ) : FM := fun a _ => vacN E (F.cur i).1 (labOf wl (F.cur i).2.1.1) (F.cur i).2.1.2 a

/-- **The product slot**: the product of the two oriented currents. -/
def prodM (p : ℕ) : FM := fun c a =>
  prodN BD (F.cur (F.prod p).1).1 (labOf wl (F.cur (F.prod p).1).2.1.1) (F.cur (F.prod p).1).2.1.2
    (labOf wl (F.cur (F.prod p).2.1).2.1.1) (F.cur (F.prod p).2.1).2.1.2 [c]
    [a / F.dimL (F.cur (F.prod p).2.1).2.1.1, a % F.dimL (F.cur (F.prod p).2.1).2.1.1]

/-- **The transport slot**: the transport of the current through the word of the letter. -/
def transM (t : ℕ) : FM := fun r c =>
  transN BD (wholeWord wl (F.tr t).1) (F.cur (F.tr t).2.1).1 (labOf wl (F.cur (F.tr t).2.1).2.1.1)
    (F.cur (F.tr t).2.1).2.1.2 (r / F.dimL (F.tr t).1.1 :: wholeIdx E.dim wl (F.tr t).1 (r % F.dimL (F.tr t).1.1))
    (wholeIdx E.dim wl (F.tr t).1 (c / F.dimL (F.cur (F.tr t).2.1).2.1.1) ++ [c % F.dimL (F.cur (F.tr t).2.1).2.1.1])

/-- **The reader slot of a current**: the rows `h_xx ω` of its diagonal reader, with the constant one. -/
def rdecM (i : ℕ) : FM := fun x a =>
  readerRow (F.dimL (F.cur i).2.1.1)
    (passBlock (passM E wl (F.cur i).2.1.1 (F.cur i).1 (F.cur i).2.1.2) q (F.dimL (F.cur i).2.1.1))
    (fun b => vacM E wl F i b 0) 1 x a

/-- **The frame fits the banks**: every current is a whole letter of one letter of the bank of its shore, every
product and transport has the canonical output current, and the vacuum of every bank letter is the flagged current
`vi s M`. -/
structure BankFit (vi : ∀ s, TableBank DL DR s → ℕ) : Prop where
  cur : ∀ i < F.nC, wl (F.cur i).2.1.1 = [(labOf wl (F.cur i).2.1.1, false)] ∧
    labOf wl (F.cur i).2.1.1 ∈ EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod)
      (DL := DL) (DR := DR) (F.cur i).1
  prodShore : ∀ p < F.nP, (F.cur (F.prod p).2.1).1 = (F.cur (F.prod p).1).1
  prodOut : ∀ p < F.nP, (F.cur (F.prod p).2.2).2.1.2 = false ∧
    labOf wl (F.cur (F.prod p).2.2).2.1.1 = prodOutN BD (F.cur (F.prod p).1).1
      (labOf wl (F.cur (F.prod p).1).2.1.1) (F.cur (F.prod p).1).2.1.2 (labOf wl (F.cur (F.prod p).2.1).2.1.1)
      (F.cur (F.prod p).2.1).2.1.2
  transOut : ∀ t < F.nT, (F.cur (F.tr t).2.2).2.1.2 = false ∧
    labOf wl (F.cur (F.tr t).2.2).2.1.1 = transOutN BD (wholeWord wl (F.tr t).1) (F.cur (F.tr t).2.1).1
      (labOf wl (F.cur (F.tr t).2.1).2.1.1) (F.cur (F.tr t).2.1).2.1.2
  vac : ∀ s M, vi s M < F.nC ∧ (F.cur (vi s M)).1 = s ∧ (F.cur (vi s M)).2.1.2 = true ∧
    wl (F.cur (vi s M)).2.1.1 = [(E.bankN s M, false)]

/-- **The matrices of the banks.** -/
structure BankMats (M : SlotName → FM) : Prop where
  vac : ∀ i, M (.vac i) = vacM E wl F i
  prodR : ∀ p, M (.prodR p) = prodM E BD wl F p
  prodS : ∀ p, M (.prodS p) = adjM (prodM E BD wl F p)
  transB : ∀ t, M (.transB t) = transM E BD wl F t
  transS : ∀ t, M (.transS t) = adjM (transM E BD wl F t)
  rdec : ∀ i, M (.rdec i) = rdecM E wl F i
  one : M .one = fun _ _ => 1

/-- The vacuum of a bank letter at the frame. -/
def vacOfF (vi : ∀ s, TableBank DL DR s → ℕ) : ∀ s, TableBank DL DR s → Letter × ℕ :=
  fun s M => ((F.cur (vi s M)).2.1, F.pos (.vac (vi s M)))

variable {E BD wl F} (ex : List (List MTok × List MTok)) {M : SlotName → FM} {M' : ℕ → FM} {d : CycCode}

/-- The passage of a letter read from the shape is the block of its passage slot. -/
theorem passR_frame (TF : TableFit E wl F) (TM : TableMats E wl M) (hag : F.Agrees ex F.lay M M') {x : ℕ}
    (hx : x < F.nL) (sh o : Bool) :
    passR (F.parts.shapeWith ex) F.lay M' F.roles sh (x, o) =
      passBlock (passM E wl x sh o) q (F.dimL x) := by
  have hq := TF.q_eq
  funext j i a b
  simp only [passR, hbOf, passBlock, lay_P, hq, roles_dim]
  by_cases h : j < q ∧ i < q ∧ a < F.dimL x ∧ b < F.dimL x
  · rw [ite_eq_left h, ite_eq_left h, F.roles_slot hx, F.aug_pos_entry ex hag (mem_pass hx sh o)]
    · show M (.pass x sh o) _ _ = _
      rw [TM.pass]
    · show a * q + j < F.roles.dim x * F.q
      rw [roles_dim, hq]; nlinarith [h.1, h.2.2.1]
    · show i * F.dimL x + b < F.q * F.roles.dim x
      rw [roles_dim, hq]; nlinarith [h.2.1, h.2.2.2]
  · rw [ite_eq_right h, ite_eq_right h]

/-- A reader row depends only on the vacuum below its dimension. -/
theorem readerRow_congr {d : ℕ} {h : ℕ → ℕ → ℕ → ℕ → ℂ} {ω ω' : ℕ → ℂ} (e : ∀ b < d, ω b = ω' b) (c : ℂ)
    (x a : ℕ) : readerRow d h ω c x a = readerRow d h ω' c x a := by
  unfold readerRow
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  exact Finset.sum_congr rfl fun b _ => by rw [e b b.isLt]

/-- The role of every current below `nC` is a listed bank current. -/
theorem mem_curRole {i : ℕ} (hi : i < F.nC) : F.curRole i ∈ F.bankRoles.curs := by
  rw [bank_curs]; exact List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩

/-- The vacuum slot of a current holds the vacuum matrix. -/
theorem vac_entry (hag : F.Agrees ex F.lay M M') (BM : BankMats E BD wl F M) {i : ℕ} (hi : i < F.nC) {a : ℕ}
    (ha : a < F.roles.dim (F.cur i).2.1.1) :
    (evenAug (F.parts.shapeWith ex) F.lay).mat M' (F.pos (.vac i)) a 0 = vacM E wl F i a 0 := by
  rw [F.aug_pos_entry ex hag (mem_vac hi) ha Nat.zero_lt_one]
  show M (.vac i) a 0 = _
  rw [BM.vac]

/-- **The banks are filled** at every assignment agreeing with the slots. -/
theorem bankFill_frame (FO : F.FrameOK d) (TF : TableFit E wl F) (TM : TableMats E wl M)
    {vi : ∀ s, TableBank DL DR s → ℕ}
    (BF : BankFit E BD wl F vi) (BM : BankMats E BD wl F M) (hag : F.Agrees ex F.lay M M') :
    BankFill E BD wl (F.parts.shapeWith ex) F.lay F.roles F.bankRoles M' where
  cur := by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := mem_bank_curs hm
    obtain ⟨h1, h2⟩ := BF.cur i hi
    refine ⟨by rw [length_letters]; exact FO.cur_lt i hi, h1, h2, fun a ha => ?_⟩
    exact F.vac_entry ex hag BM hi ha
  dual := by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := mem_bank_curs hm
    have hd := FO.cur_dual i hi
    have e : F.bankRoles.cur (F.curRole i).2.2.2 = F.curRole (F.cur i).2.2 := F.bank_cur hd.1
    rw [e]
    exact ⟨mem_curRole hd.1, hd.2.1, hd.2.2⟩
  prodCover := by
    intro i hi j hj hs
    rw [length_bank_curs] at hi hj
    rw [F.bank_cur_fst hi, F.bank_cur_fst hj] at hs
    obtain ⟨p, hp, h1, h2⟩ := FO.prod_cover i hi j hj hs
    exact ⟨F.prodRole p, by rw [bank_prods]; exact List.mem_map.2 ⟨p, List.mem_range.2 hp, rfl⟩, h1, h2⟩
  prod := by
    intro p hp
    rw [bank_prods, List.mem_map] at hp
    obtain ⟨p, hp, rfl⟩ := hp
    have hp' := List.mem_range.1 hp
    obtain ⟨h1, h2, h3, h4⟩ := FO.prod_ok p hp'
    have hm := mem_prods hp'
    have e1 : F.bankRoles.cur (F.prodRole p).1 = F.curRole (F.prod p).1 := F.bank_cur h1
    have e2 : F.bankRoles.cur (F.prodRole p).2.1 = F.curRole (F.prod p).2.1 := F.bank_cur h2
    have e3 : F.bankRoles.cur (F.prodRole p).2.2.1 = F.curRole (F.prod p).2.2 := F.bank_cur h3
    rw [e1, e2, e3]
    refine ⟨mem_curRole h1, mem_curRole h2, mem_curRole h3, BF.prodShore p hp', h4, (BF.prodOut p hp').1,
      (BF.prodOut p hp').2, fun c hc a ha => ?_, fun a ha c hc => ?_⟩
    · show (evenAug (F.parts.shapeWith ex) F.lay).mat M' (F.pos (.prodR p)) c a = _
      rw [F.aug_pos_entry ex hag hm.1 hc ha]
      show M (.prodR p) c a = _
      rw [BM.prodR, prodM, roles_dim]
      rfl
    · show (evenAug (F.parts.shapeWith ex) F.lay).mat M' (F.pos (.prodS p)) a c =
        star ((evenAug (F.parts.shapeWith ex) F.lay).mat M' (F.pos (.prodR p)) c a)
      rw [F.aug_pos_entry ex hag hm.2 ha hc, F.aug_pos_entry ex hag hm.1 hc ha]
      show M (.prodS p) a c = star (M (.prodR p) c a)
      rw [BM.prodS, BM.prodR]
      rfl
  transCover := by
    intro x hx b i hi
    rw [length_letters] at hx
    rw [length_bank_curs] at hi
    obtain ⟨t, ht, h1, h2⟩ := FO.trans_cover x hx b i hi
    exact ⟨F.transRole t, by rw [bank_trans]; exact List.mem_map.2 ⟨t, List.mem_range.2 ht, rfl⟩, h1, h2⟩
  trans := by
    intro t ht
    rw [bank_trans, List.mem_map] at ht
    obtain ⟨t, ht, rfl⟩ := ht
    have ht' := List.mem_range.1 ht
    obtain ⟨h1, h2, h3, h4⟩ := FO.trans_ok t ht'
    have hm := mem_trans ht'
    have e2 : F.bankRoles.cur (F.transRole t).2.1 = F.curRole (F.tr t).2.1 := F.bank_cur h2
    have e3 : F.bankRoles.cur (F.transRole t).2.2.1 = F.curRole (F.tr t).2.2 := F.bank_cur h3
    rw [e2, e3]
    refine ⟨by rw [length_letters]; exact h1, mem_curRole h2, mem_curRole h3, h4, (BF.transOut t ht').1,
      (BF.transOut t ht').2, fun r hr c hc => ?_, fun c hc r hr => ?_⟩
    · show (evenAug (F.parts.shapeWith ex) F.lay).mat M' (F.pos (.transB t)) r c = _
      rw [F.aug_pos_entry ex hag hm.1 hr hc]
      show M (.transB t) r c = _
      rw [BM.transB, transM, roles_dim]
      rfl
    · show (evenAug (F.parts.shapeWith ex) F.lay).mat M' (F.pos (.transS t)) c r =
        star ((evenAug (F.parts.shapeWith ex) F.lay).mat M' (F.pos (.transB t)) r c)
      rw [F.aug_pos_entry ex hag hm.2 hc hr, F.aug_pos_entry ex hag hm.1 hr hc]
      show M (.transS t) c r = star (M (.transB t) r c)
      rw [BM.transS, BM.transB]
      rfl
  readerCover := by
    intro i hi
    rw [length_bank_curs] at hi
    exact ⟨(i, 2 + i), by rw [bank_readers]; exact List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩, rfl⟩
  reader := by
    intro r hr
    rw [bank_readers, List.mem_map] at hr
    obtain ⟨i, hi, rfl⟩ := hr
    have hi' := List.mem_range.1 hi
    have hx := FO.cur_lt i hi'
    have e1 : F.roles.decoders.getD (2 + i) default =
        (0, (F.cur i).1, [((F.cur i).2.1.1, !(F.cur i).2.1.2)], F.pos (.rdec i)) := by
      rw [roles_decoders]; exact F.decs_rdec hi'
    have e2 : F.bankRoles.cur i = F.curRole i := F.bank_cur hi'
    simp only [e1, e2]
    refine ⟨rfl, rfl, fun x hxP a ha => ?_⟩
    have hP : F.lay.P = q := by rw [lay_P, TF.q_eq]
    rw [F.aug_pos_entry ex hag (mem_rdec hi') (by rw [lay_P] at hxP; exact hxP) (by
      show a < wdim F.roles [((F.cur i).2.1.1, !(F.cur i).2.1.2)]
      rw [wdim_roles, wd_single, ← roles_dim]; exact ha)]
    show M (.rdec i) x a = _
    rw [BM.rdec, rdecM, show F.curRole i = ((F.cur i).1, (F.cur i).2.1, F.pos (.vac i), (F.cur i).2.2) from rfl]
    simp only
    rw [show (F.cur i).2.1 = ((F.cur i).2.1.1, (F.cur i).2.1.2) from rfl, F.passR_frame ex TF TM hag hx, roles_dim,
      bank_cslot, F.aug_pos_entry ex hag mem_one Nat.zero_lt_one Nat.zero_lt_one]
    show _ = readerRow _ _ _ (M .one 0 0) x a
    rw [BM.one]
    refine readerRow_congr (fun b hb => ?_) 1 x a
    rw [F.vac_entry ex hag BM hi' (by rw [roles_dim]; exact hb)]
  consts := by
    intro sh
    rw [bank_cslot, bank_cinv, F.aug_pos_entry ex hag mem_one Nat.zero_lt_one Nat.zero_lt_one]
    show M .one 0 0 = 1 ∧ M .one 0 0 = 1
    rw [BM.one]
    exact ⟨rfl, rfl⟩

/-- **The vacuum columns of the flagged currents are the conjugate canonical vacua.** -/
theorem vacFill_frame (FO : F.FrameOK d) {vi : ∀ s, TableBank DL DR s → ℕ} (BF : BankFit E BD wl F vi)
    (BM : BankMats E BD wl F M) (hag : F.Agrees ex F.lay M M') :
    VacFill E (F.vacOfF vi) wl (F.parts.shapeWith ex) F.lay F.roles M' where
  letter := by
    intro sh N
    obtain ⟨h1, -, h3, h4⟩ := BF.vac sh N
    exact ⟨h3, by rw [length_letters]; exact FO.cur_lt _ h1, h4⟩
  col := by
    intro sh N c hc
    obtain ⟨h1, h2, h3, h4⟩ := BF.vac sh N
    show (evenAug (F.parts.shapeWith ex) F.lay).mat M' (F.pos (.vac (vi sh N))) c 0 = _
    rw [F.vac_entry ex hag BM h1 hc]
    have hlab : labOf wl (F.cur (vi sh N)).2.1.1 = E.bankN sh N := by
      rw [labOf, h4]; rfl
    simp only [vacM, hlab, h2, h3, vacN, ↓reduceIte, cvacN_bank]

/-- **The decoder of the reader of a current has its squares.** -/
theorem readerSquares_frame (FO : F.FrameOK d) (TF : TableFit E wl F) (TM : TableMats E wl M)
    {vi : ∀ s, TableBank DL DR s → ℕ} (BF : BankFit E BD wl F vi) (BM : BankMats E BD wl F M)
    (hag : F.Agrees ex F.lay M M') {i : ℕ} (hi : i < F.nC) :
    DecoderSquares (F.parts.shapeWith ex) F.lay M' F.roles
      (0, (F.cur i).1, [((F.cur i).2.1.1, !(F.cur i).2.1.2)], F.pos (.rdec i)) := by
  have W := F.wholeFill_frame ex TF TM hag
  have BFill := F.bankFill_frame ex FO TF TM BF BM hag
  have BL := bankLaws_of_fill W BFill
  have RL := F.roleLaws_noDec ex TF TM hag
  have BLn := F.baseLaws_noDec ex TF TM hag
  have hx := FO.cur_lt i hi
  have hxr : (F.cur i).2.1.1 < F.rolesNoDec.letters.length := by
    rw [show F.rolesNoDec.letters = F.roles.letters from rfl, length_letters]; exact hx
  have hrd := BFill.reader (i, 2 + i) (by rw [bank_readers]; exact List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
  have e1 : F.roles.decoders.getD (2 + i) default =
      (0, (F.cur i).1, [((F.cur i).2.1.1, !(F.cur i).2.1.2)], F.pos (.rdec i)) := by
    rw [roles_decoders]; exact F.decs_rdec hi
  have e2 : F.bankRoles.cur i = F.curRole i := F.bank_cur hi
  simp only [e1, e2] at hrd
  refine decoderSquares_reader (F.had_frame ex TF TM hag) (M := (F.cur i).2.1) rfl
    (magicAt_of_magicBlocks (RL.magic _) (List.mem_range.2 hxr)) (fun sh j i' a b => RL.mate sh _ hxr j i' a b)
    (letterCube_sigma_congr (BLn.cubeOne _ hxr) (fun f c y x hf hc hy hx' => F.cross_frame ex TF TM hag hf hc hy hx')
      (fun f c y x hf hc hy hx' => F.cross_frame ex TF TM hag hf hc hy hx'))
    (fun b => (evenAug (F.parts.shapeWith ex) F.lay).mat M' (F.pos (.vac i)) b 0)
    (BL.oppVac (F.curRole i) (mem_curRole hi)) _ hrd.2.2

end CertFrame

end SymPlGH.Decision.Even.Exist
