module

public import SymPlGH.Paper.Section44ExtendDefs
public import SymPlGH.Decision.Compile.Bal.Graded.SupplyT

/-!
# The sentence of a certificate with appended slots and further identities (Theorem 44.4)

The recorded dimensions of the presented conjugates of (VB2) are slots and further identities appended after those
of a certificate (`Shape.appendSI`). When every slot that the certificate reads lies below the appended slots
(`SlotsBelow`), the appended slots carry no constants and the appended identities hold, the sentence of the
certificate carries over.

* `oddTests_appendSI`: the tests of the sorted odd branch are those of the certificate;
* `TestsBelow ts N`: the slots of the tests `ts` lie below `N`; `testsBelow_oddTests`: so do those of a valid
  certificate of the sorted odd branch;
* `compileVT_appendSI`: passing data in a model of the certificate, with linear tests and requests, give a success of
  the sentence of the certificate with the appended slots and identities.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.PrintedRows

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Run SymPlGH.Decision.RealTest

namespace AppendSI

variable {s : Shape} {vs : List DSlot} {ids : List (List MTok × List MTok)}

/-! ### The slots below the appended ones -/

theorem rows_lt {k : ℕ} (hk : k < s.mats.length) : (s.appendSI vs ids).rows k = s.rows k :=
  s.rows_extend_lt vs _ hk

theorem cols_lt {k : ℕ} (hk : k < s.mats.length) : (s.appendSI vs ids).cols k = s.cols k :=
  s.cols_extend_lt vs _ hk

theorem mat_lt (A : ℕ → FM) {k : ℕ} (hk : k < s.mats.length) :
    (s.appendSI vs ids).mat (s.extendA A vs) k = s.mat A k :=
  s.mat_extend_lt vs _ A hk

theorem mvar_lt {k : ℕ} (hk : k < s.mats.length) : (s.appendSI vs ids).mvar k = s.mvar k := by
  unfold Shape.mvar
  rw [rows_lt hk, cols_lt hk]

theorem mat_ge (A : ℕ → FM) {k : ℕ} (hk : ¬ k < s.mats.length) : s.mat A k = 0 := by
  rw [Shape.mat, s.rows_eq_zero hk]
  funext i j
  simp [fbox]

/-- An entry of a table of slot indices, or the default `0`, lies below `N`. -/
theorem getD_getD_lt {L : List (List ℕ)} {N : ℕ} (h : ∀ row ∈ L, ∀ k ∈ row, k < N) (h0 : 0 < N) (a b : ℕ) :
    (L.getD a []).getD b 0 < N := by
  rcases ha : L[a]? with _ | row
  · simp [List.getD_eq_getElem?_getD, ha, h0]
  · have hr : row ∈ L := List.mem_of_getElem? ha
    rcases hb : row[b]? with _ | k
    · simp [List.getD_eq_getElem?_getD, ha, hb, h0]
    · simpa [List.getD_eq_getElem?_getD, ha, hb] using h row hr k (List.mem_of_getElem? hb)

variable {g : GPart} {A : ℕ → FM}

/-- A nonzero reference reads some slot. -/
theorem pos_of_kdim (ha : s.ActionChecks A) (hk : 0 < s.kdim) : 0 < s.mats.length := by
  by_contra h0
  have h1 : ∀ i, s.regL A i = 0 := fun i => by
    funext m n
    simp [Shape.regL, fmat, mat_ge (s := s) A (k := s.actLIdx 0 i) (by omega)]
  have h := ha.sumSq
  simp only [h1, mul_zero, Finset.sum_const_zero] at h
  have := congrFun (congrFun h ⟨0, hk⟩) ⟨0, hk⟩
  simp at this

/-- Symmetric letters read some slot. -/
theorem pos_of_nsym (hB : SlotsBelow s g s.mats.length) (hsym : s.SymChecks A) (hn : 0 < s.nsym) :
    0 < s.mats.length := by
  by_contra h0
  have hz : ∀ k, SM.eval (fun _ => 0) ((fun _ => ([] : SM)) k) = s.mat A k := fun k => by
    rw [eval_nil, mat_ge A (by omega)]
  have h := hsym _ _ hz
  unfold Shape.symF at h
  split_ifs at h with h1 h2
  · omega
  · obtain ⟨t, ht⟩ := List.exists_mem_of_length_pos (by omega : 0 < s.symGens.length)
    have := hB.symGens t ht
    omega
  · exact absurd (h _ (List.mem_singleton.2 rfl)) (by simp [RFormula.Holds])

/-! ### The slots read by a model -/

/-- The slots of all symmetric generators lie below the appended ones. -/
theorem allSym_lt (hB : SlotsBelow s g s.mats.length) (h0 : 0 < s.nsym → 0 < s.mats.length) :
    ∀ e ∈ s.allSym, e.2.2 < s.mats.length := by
  intro e he
  rcases List.mem_append.1 he with he | he
  · exact hB.symGens e he
  · unfold Shape.swapGens at he
    obtain ⟨a, ha, he⟩ := List.mem_flatMap.1 he
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 he
    exact getD_getD_lt hB.swaps (h0 (by simp at ha; omega)) a b

/-- The slots of the blocks lie below the appended ones. -/
theorem eblk_lt (hB : SlotsBelow s g s.mats.length) {i l : ℕ} {x : ℕ × List ℕ × ℕ} (hx : x ∈ s.eblk i l) :
    x.2.2 < s.mats.length := by
  unfold Shape.eblk at hx
  rcases ha : s.eblocks[i]? with _ | row
  · simp [List.getD_eq_getElem?_getD, ha] at hx
  · rcases hb : row[l]? with _ | blk
    · simp [List.getD_eq_getElem?_getD, ha, hb] at hx
    · simp only [List.getD_eq_getElem?_getD, ha, hb, Option.getD_some] at hx
      exact hB.eblocks row (List.mem_of_getElem? ha) blk (List.mem_of_getElem? hb) x hx

/-- **The model of a shape is a model of the shape with appended slots**, when its action slots lie below them. -/
def appendModel (M : Model s A) (hact : ∀ c i, i < s.kdim → s.actLIdx c i < s.mats.length)
    (hactR : ∀ c i, i < s.kdim → s.actRIdx c i < s.mats.length) :
    Model (s.appendSI vs ids) (s.extendA A vs) where
  C := M.C
  cat := M.cat
  mon := M.mon
  preadd := M.preadd
  lin := M.lin
  mpre := M.mpre
  mlin := M.mlin
  d := M.d
  r := M.r
  Lt := M.Lt
  ol_Lt := M.ol_Lt
  u_eq := M.u_eq
  dim_eq := M.dim_eq
  lact_one := fun c hc i hi => by
    rw [show (s.appendSI vs ids).actLIdx c i = s.actLIdx c i from rfl, mat_lt A (hact c i hi)]
    exact M.lact_one c hc i hi
  ract_one := fun c hc i hi => by
    rw [show (s.appendSI vs ids).actRIdx c i = s.actRIdx c i from rfl, mat_lt A (hactR c i hi)]
    exact M.ract_one c hc i hi
  lact_cons := M.lact_cons
  ract_cons := M.ract_cons
  fProgram_single := M.fProgram_single
  fProgram_cons := M.fProgram_cons

variable {M : Model s A} {hact : ∀ c i, i < s.kdim → s.actLIdx c i < s.mats.length}
  {hactR : ∀ c i, i < s.kdim → s.actRIdx c i < s.mats.length}

/-- The data of the word lemma in the model, in the model of the shape with appended slots. -/
def appendData (Dt : M.WData) : (appendModel (vs := vs) (ids := ids) M hact hactR).WData :=
  ⟨Dt.P, Dt.bs, Dt.E, Dt.gens, Dt.G⟩

theorem tv_append (hgen : ∀ e ∈ s.allSym, e.2.2 < s.mats.length) :
    ∀ t : UTm, (appendModel (vs := vs) (ids := ids) M hact hactR).tv t = M.tv t
  | .id W => rfl
  | .comp f g => by
    simp only [Model.tv]
    rw [tv_append hgen f, tv_append hgen g]
    rcases M.tv f with _ | ⟨U, V, φ⟩ <;> rcases M.tv g with _ | ⟨V', W, ψ⟩ <;> rfl
  | .tensor f g => by
    simp only [Model.tv]
    rw [tv_append hgen f, tv_append hgen g]
    rcases M.tv f with _ | ⟨U, V, φ⟩ <;> rcases M.tv g with _ | ⟨V', W, ψ⟩ <;> rfl
  | .adj f => by
    simp only [Model.tv]
    rw [tv_append hgen f]
    rcases M.tv f with _ | ⟨U, V, φ⟩ <;> rfl
  | .assoc U V W => rfl
  | .assocI U V W => rfl
  | .lu U => rfl
  | .luI U => rfl
  | .ru U => rfl
  | .ruI U => rfl
  | .gen k => by
    simp only [Model.tv, Model.base]
    split_ifs with h1 h2 h2
    · rw [show (s.appendSI vs ids).gen k = s.gen k from rfl, mat_lt A (hgen _ (s.gen_mem h2))]
      rfl
    · exact absurd h1 h2
    · exact absurd h2 h1
    · rfl

theorem lvals_append (hgen : ∀ e ∈ s.allSym, e.2.2 < s.mats.length) (U V : Word s.Sym) :
    (appendModel (vs := vs) (ids := ids) M hact hactR).lvals U V = M.lvals U V := by
  have h : (appendModel (vs := vs) (ids := ids) M hact hactR).tv = M.tv := funext (tv_append hgen)
  have hat : ∀ o, (appendModel (vs := vs) (ids := ids) M hact hactR).atUV U V o = M.atUV U V o := by
    intro o
    rcases o with _ | ⟨U', V', φ⟩
    · rfl
    · simp only [Model.atUV]
  unfold Model.lvals
  rw [h]
  refine List.flatMap_congr fun e _ => ?_
  split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1 h2 | exact absurd h2 h1 |
    exact congrArg (fun F => List.filterMap F e.2.2) (funext fun t => hat _)

theorem ocode_append : ∀ i : Option s.Rem, (s.appendSI vs ids).ocode i = s.ocode i
  | none => rfl
  | some _ => rfl

theorem hterms_append (hB : SlotsBelow s g s.mats.length) (hgen : ∀ e ∈ s.allSym, e.2.2 < s.mats.length)
    (i j : Option s.Rem) (U V : Word s.Sym) :
    (appendModel (vs := vs) (ids := ids) M hact hactR).hterms i j U V = M.hterms i j U V := by
  unfold Model.hterms Model.bterms Model.rterms
  congr 1
  · refine List.flatMap_congr fun b hb => ?_
    rw [lvals_append hgen, mat_lt A (hB.bmaps b hb), ocode_append, ocode_append]
    split_ifs <;> rfl
  · rw [lvals_append hgen]
    rfl

theorem lmem_append (hB : SlotsBelow s g s.mats.length) (hgen : ∀ e ∈ s.allSym, e.2.2 < s.mats.length)
    {i : Option s.Rem} {U : Word s.Sym} {j : Option s.Rem} {V : Word s.Sym}
    (m : normal M.R M.D i U ⟶ normal M.R M.D j V) :
    (appendModel (vs := vs) (ids := ids) M hact hactR).LMem i U j V m ↔ M.LMem i U j V m := by
  unfold Model.LMem
  rw [hterms_append hB hgen]
  rfl

theorem slotOK_append {X Y : M.C} {k : ℕ} (hk : k < s.mats.length) :
    (appendModel (vs := vs) (ids := ids) M hact hactR).SlotOK X Y k ↔ M.SlotOK X Y k := by
  unfold Model.SlotOK
  rw [rows_lt hk, cols_lt hk, mat_lt A hk]
  rfl

theorem rcode_append : ∀ i : Option s.Rem, (s.appendSI vs ids).rcode i = s.rcode i
  | none => rfl
  | some _ => rfl

theorem rl_append (i : Option s.Rem) : (s.appendSI vs ids).rl i = s.rl i := by
  simp only [Shape.rl, rcode_append]

theorem gc_append : (s.appendSI vs ids).gc = s.gc := funext fun x => by cases x <;> rfl

/-- A relation of two lists that holds at the members of the second carries over. -/
theorem forall₂_imp_of_mem_right {α β : Type*} {R R' : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → (∀ a b, b ∈ l₂ → R a b → R' a b) →
      List.Forall₂ R' l₁ l₂
  | [], [], _, _ => List.Forall₂.nil
  | _ :: _, _ :: _, List.Forall₂.cons h hs, H =>
    List.Forall₂.cons (H _ _ List.mem_cons_self h)
      (forall₂_imp_of_mem_right hs fun a b hb => H a b (List.mem_cons_of_mem _ hb))

variable {Dt : M.WData}

/-- **Data read from the shape are read from the shape with appended slots.** -/
theorem matches_append (hB : SlotsBelow s g s.mats.length) (hpos : 0 < s.nsym → 0 < s.mats.length)
    (hD : Dt.Matches) : (appendData (vs := vs) (ids := ids) (hact := hact) (hactR := hactR) Dt).Matches := by
  have hgen := allSym_lt hB hpos
  refine ⟨fun a b => ?_, fun a l => ?_, fun x => ?_, fun b hb i j hi hj => ?_, fun i l => ?_, fun U V f => ?_,
    fun X Y f => ?_⟩
  · rw [show (s.appendSI vs ids).swapIdx a b = s.swapIdx a b from rfl,
      mat_lt A (show s.swapIdx a b < _ from
        getD_getD_lt hB.swaps (hpos (Nat.lt_of_le_of_lt (Nat.zero_le _) a.2)) _ _)]
    exact hD.swap a b
  · rw [show (s.appendSI vs ids).passIdx a l = s.passIdx a l from rfl,
      mat_lt A (show s.passIdx a l < _ from
        getD_getD_lt hB.remPass (hpos (Nat.lt_of_le_of_lt (Nat.zero_le _) a.2)) _ _)]
    exact hD.remPass a l
  · obtain ⟨b, hb, h1, h2, h3, h4⟩ := hD.bs_to x
    refine ⟨b, hb, ?_, ?_, h3, ?_⟩
    · rw [ocode_append]; exact h1
    · rw [ocode_append]; exact h2
    · rw [mat_lt A (hB.bmaps b hb)]; exact h4
  · rw [ocode_append] at hi hj
    obtain ⟨x, h1, h2⟩ := hD.bs_from b hb i j hi hj
    refine ⟨x, h1, ?_⟩
    rw [mat_lt A (hB.bmaps b hb)]
    exact h2
  · rw [ocode_append]
    exact forall₂_imp_of_mem_right (hD.blocks i l) fun x e he h => ⟨h.1, h.2.1, by
      rw [mat_lt A (eblk_lt hB he)]; exact h.2.2⟩
  · refine (hD.gens U V f).trans ?_
    constructor
    · rintro ⟨e, he, h1, h2, h3⟩
      exact ⟨e, he, h1, h2, by rw [mat_lt A (hgen e he)]; exact h3⟩
    · rintro ⟨e, he, h1, h2, h3⟩
      exact ⟨e, he, h1, h2, by rw [mat_lt A (hgen e he)] at h3; exact h3⟩
  · refine (hD.G X Y f).trans ?_
    constructor
    · rintro ⟨e, he, h1, h2, h3⟩
      exact ⟨e, he, h1, h2, by rw [mat_lt A (hB.catGens e he)]; exact h3⟩
    · rintro ⟨e, he, h1, h2, h3⟩
      exact ⟨e, he, h1, h2, by rw [mat_lt A (hB.catGens e he)] at h3; exact h3⟩

/-- **The map tests carry over.** -/
theorem slotsRead_append (hB : SlotsBelow s g s.mats.length) (hpos : 0 < s.nsym → 0 < s.mats.length)
    (hS : M.SlotsRead) : (appendModel (vs := vs) (ids := ids) M hact hactR).SlotsRead := by
  have hgen := allSym_lt hB hpos
  refine ⟨fun a b => ?_, fun a l => ?_, fun b hb i j hi hj => ?_, fun i l x hx => ?_, fun e he => ?_,
    fun e he => ?_⟩
  · exact (slotOK_append (getD_getD_lt hB.swaps (hpos (Nat.lt_of_le_of_lt (Nat.zero_le _) a.2)) _ _)).2
      (hS.swap a b)
  · exact (slotOK_append (getD_getD_lt hB.remPass (hpos (Nat.lt_of_le_of_lt (Nat.zero_le _) a.2)) _ _)).2
      (hS.remPass a l)
  · rw [ocode_append] at hi hj
    exact (slotOK_append (hB.bmaps b hb)).2 (hS.bmap b hb i j hi hj)
  · rw [ocode_append] at hx
    exact (slotOK_append (eblk_lt hB hx)).2 (hS.block i l x hx)
  · exact (slotOK_append (hgen e he)).2 (hS.symGen e he)
  · exact (slotOK_append (hB.catGens e he)).2 (hS.catGen e he)

/-- **The listed checks carry over.** -/
theorem listedChecks_append (hB : SlotsBelow s g s.mats.length) (hpos : 0 < s.nsym → 0 < s.mats.length)
    (hc : M.ListedChecksAt Dt) :
    (appendModel (vs := vs) (ids := ids) M hact hactR).ListedChecksAt
      (appendData (vs := vs) (ids := ids) (hact := hact) (hactR := hactR) Dt) := by
  have hgen := allSym_lt hB hpos
  exact
    { slots := slotsRead_append hB hpos hc.slots
      unitary := hc.unitary
      isometric := hc.isometric
      pairs := fun x y => (lmem_append hB hgen _).2 (hc.pairs x y)
      adjoints := fun x => (lmem_append hB hgen _).2 (hc.adjoints x)
      remainder := fun b l x hx y hy => (lmem_append hB hgen _).2 (hc.remainder b l x hx y hy)
      range := fun i m x hx y hy => (lmem_append hB hgen _).2 (hc.range i m x hx y hy)
      pfx := fun i _ _ b x hx y hy => (lmem_append hB hgen _).2 (hc.pfx i b x hx y hy)
      slides := hc.slides
      passages := fun l U V g hg => (lmem_append hB hgen _).2 (hc.passages l U V g hg)
      catSlides := hc.catSlides
      contexts := fun X Y g hg i hi q₀ h₀ q₀' h₀' => (lmem_append hB hgen _).2 (hc.contexts X Y g hg i hi q₀ h₀ q₀' h₀') }

/-! ### The checks on the matrices -/

/-- The decoded value of a test whose slots lie below the appended ones. -/
theorem decodeF_append {t : TestSpec} (h1 : t.2.1.1 < s.mats.length) (h2 : t.2.1.2 < s.mats.length) (F : FM) :
    (s.appendSI vs ids).decodeF (s.extendA A vs) t F = s.decodeF A t F := by
  unfold Shape.decodeF
  rw [rows_lt h2, cols_lt h1, mat_lt A h1, mat_lt A h2]
  simp only [rl_append]
  rfl

/-- **The linear tests carry over** when their slots lie below the appended ones. -/
theorem replica_append (hB : SlotsBelow s g s.mats.length) (hpos : 0 < s.nsym → 0 < s.mats.length)
    {ts : List TestSpec} (hts : ∀ t ∈ ts, t.2.1.1 < s.mats.length ∧ t.2.1.2 < s.mats.length)
    (hr : M.ReplicaAt ts) : (appendModel (vs := vs) (ids := ids) M hact hactR).ReplicaAt ts := by
  have hgen := allSym_lt hB hpos
  intro t ht h hh q hq
  rw [hterms_append hB hgen] at hh
  rw [decodeF_append (hts t ht).1 (hts t ht).2]
  exact hr t ht h hh q hq

/-- The appended slots carry no constants. -/
theorem lits_append (hlit : ∀ h ∈ vs, h.2.2.1 = none) {L : List ℝ} (hl : s.Lits L A) :
    (s.appendSI vs ids).Lits L (s.extendA A vs) := by
  intro k lit hk i hi j hj
  by_cases hkN : k < s.mats.length
  · rw [show (s.appendSI vs ids).litOf k = s.litOf k from s.litOf_extend_lt vs _ hkN] at hk
    rw [rows_lt hkN] at hi
    rw [cols_lt hkN] at hj
    rw [Shape.extendA_lt s vs A hkN]
    exact hl k lit hk i hi j hj
  · exfalso
    unfold Shape.litOf at hk
    rw [Shape.mats_appendSI, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
      List.getElem?_map] at hk
    rcases h : vs[k - s.mats.length]? with _ | x
    · simp [h] at hk
    · simp [h, DSlot.entry, hlit x (List.mem_of_getElem? h)] at hk

/-- The matrices of the shape with appended slots are boxed. -/
theorem boxed_append (hvs : ∀ h ∈ vs, Boxed h.1 h.2.1 h.2.2.2) (hb : ∀ k, Boxed (s.rows k) (s.cols k) (A k))
    (k : ℕ) : Boxed ((s.appendSI vs ids).rows k) ((s.appendSI vs ids).cols k) (s.extendA A vs k) := by
  by_cases hkN : k < s.mats.length
  · rw [rows_lt hkN, cols_lt hkN, Shape.extendA_lt s vs A hkN]
    exact hb k
  · have hm : (s.appendSI vs ids).mats.getD k (0, 0, none) =
        ((vs[k - s.mats.length]?).map DSlot.entry).getD (0, 0, none) := by
      rw [Shape.mats_appendSI, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
        List.getElem?_map]
    have hA : s.extendA A vs k = ((vs[k - s.mats.length]?).map fun h => h.2.2.2).getD 0 := by
      simp only [Shape.extendA, hkN, ite_false, List.getD_eq_getElem?_getD]
      rcases vs[k - s.mats.length]? <;> rfl
    unfold Shape.rows Shape.cols
    rw [hm, hA]
    rcases h : vs[k - s.mats.length]? with _ | x
    · intro i j _
      rfl
    · exact hvs x (List.mem_of_getElem? h)

/-- **The action checks carry over.** -/
theorem action_append (hL : ∀ c i, i < s.kdim → s.actLIdx c i < s.mats.length)
    (hR : ∀ c i, i < s.kdim → s.actRIdx c i < s.mats.length) (ha : s.ActionChecks A) :
    (s.appendSI vs ids).ActionChecks (s.extendA A vs) := by
  have hreg : ∀ i : Fin (s.appendSI vs ids).kdim,
      (s.appendSI vs ids).regL (s.extendA A vs) i = s.regL A i := fun i => by
    unfold Shape.regL
    rw [show (s.appendSI vs ids).actLIdx 0 i = s.actLIdx 0 i from rfl, mat_lt A (hL 0 i i.2)]
    rfl
  have hregR : ∀ i : Fin (s.appendSI vs ids).kdim,
      (s.appendSI vs ids).regR (s.extendA A vs) i = s.regR A i := fun i => by
    unfold Shape.regR
    rw [show (s.appendSI vs ids).actRIdx 0 i = s.actRIdx 0 i from rfl, mat_lt A (hR 0 i i.2)]
    rfl
  have hletL : ∀ g (i : Fin (s.appendSI vs ids).kdim),
      (s.appendSI vs ids).letL (s.extendA A vs) g i = s.letL A g i := fun g i => by
    unfold Shape.letL
    rw [show (s.appendSI vs ids).actLIdx (g + 1) i = s.actLIdx (g + 1) i from rfl, mat_lt A (hL _ i i.2)]
    rfl
  have hletR : ∀ g (i : Fin (s.appendSI vs ids).kdim),
      (s.appendSI vs ids).letR (s.extendA A vs) g i = s.letR A g i := fun g i => by
    unfold Shape.letR
    rw [show (s.appendSI vs ids).actRIdx (g + 1) i = s.actRIdx (g + 1) i from rfl, mat_lt A (hR _ i i.2)]
    rfl
  have hcst : ∀ l i j : Fin (s.appendSI vs ids).kdim,
      (s.appendSI vs ids).cst (s.extendA A vs) l i j = s.cst A l i j := fun l i j => by
    unfold Shape.cst
    rw [hreg, hreg, hreg]
  obtain ⟨sa, orth, sumSq, mul, regLeft, regRight, letters⟩ := ha
  refine ⟨fun i => ?_, fun i j => ?_, ?_, fun i j => ?_, fun i m n => ?_, fun i m n => ?_, fun g hg => ?_⟩
  · rw [hreg]; exact sa i
  · rw [hreg, hreg]; exact orth i j
  · simp only [hreg]; exact sumSq
  · simp only [hreg, hcst]; exact mul i j
  · rw [hreg, hcst]; exact regLeft i m n
  · rw [hregR, hcst]; exact regRight i m n
  · obtain ⟨mulL, unitL, saL, mulR, unitR, saR, comm⟩ := letters g hg
    refine ⟨fun i j => ?_, ?_, fun i => ?_, fun i j => ?_, ?_, fun i => ?_, fun i j => ?_⟩
    · simp only [hletL, hcst]; exact mulL i j
    · simp only [hletL, hreg]; exact unitL
    · rw [hletL]; exact saL i
    · simp only [hletR, hcst]; exact mulR i j
    · simp only [hletR, hreg]; exact unitR
    · rw [hletR]; exact saR i
    · rw [hletL, hletR]; exact comm i j

/-! ### Token lists reading slots below the appended ones -/

theorem mstep_congr_slots {α : Type} (o o' : MOps α) (rows rows' cols cols' : ℕ → ℕ) (hid : o.idm = o'.idm)
    (hmul : o.mul = o'.mul) (hkr : o.kron = o'.kron) (had : o.adj = o'.adj) (hadd : o.add = o'.add)
    (hneg : o.neg = o'.neg) (t : MTok)
    (ht : t.1 = 0 → o.mat t.2.1 = o'.mat t.2.1 ∧ rows t.2.1 = rows' t.2.1 ∧ cols t.2.1 = cols' t.2.1)
    (st : Option (List (ℕ × ℕ × α))) : mstep o rows cols st t = mstep o' rows' cols' st t := by
  obtain ⟨m, i, mu, kr, ad, ab, ng⟩ := o
  obtain ⟨m', i', mu', kr', ad', ab', ng'⟩ := o'
  simp only at hid hmul hkr had hadd hneg ht
  subst hid hmul hkr had hadd hneg
  obtain ⟨k, n, x⟩ := t
  rcases st with _ | _ | ⟨b, _ | ⟨a, st⟩⟩ <;> rcases k with _ | _ | _ | _ | _ | _ | _ | k <;>
    simp_all [mstep]

theorem mres_congr {α : Type} (o o' : MOps α) (rows rows' cols cols' : ℕ → ℕ) (hid : o.idm = o'.idm)
    (hmul : o.mul = o'.mul) (hkr : o.kron = o'.kron) (had : o.adj = o'.adj) (hadd : o.add = o'.add)
    (hneg : o.neg = o'.neg) (ts : List MTok)
    (h : ∀ t ∈ ts, t.1 = 0 → o.mat t.2.1 = o'.mat t.2.1 ∧ rows t.2.1 = rows' t.2.1 ∧ cols t.2.1 = cols' t.2.1) :
    mres o rows cols ts = mres o' rows' cols' ts := by
  have key : ∀ l : List MTok,
      (∀ t ∈ l, t.1 = 0 → o.mat t.2.1 = o'.mat t.2.1 ∧ rows t.2.1 = rows' t.2.1 ∧ cols t.2.1 = cols' t.2.1) →
      ∀ st, l.foldl (mstep o rows cols) st = l.foldl (mstep o' rows' cols') st := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons t l ih =>
      intro hl st
      rw [List.foldl_cons, List.foldl_cons,
        mstep_congr_slots o o' rows rows' cols cols' hid hmul hkr had hadd hneg t (hl t List.mem_cons_self) st]
      exact ih (fun t' ht' => hl t' (List.mem_cons_of_mem _ ht')) _
  unfold mres
  rw [key ts h]

/-- **The further identities carry over**, with the appended identities holding. -/
theorem extra_append (hB : SlotsBelow s g s.mats.length)
    (hnew : ∀ e ∈ ids, ∃ (r c : ℕ) (F G : FM),
      mres (fOps ((s.appendSI vs ids).mat (s.extendA A vs))) (s.appendSI vs ids).rows (s.appendSI vs ids).cols
        e.1 = some (r, c, F) ∧
      mres (fOps ((s.appendSI vs ids).mat (s.extendA A vs))) (s.appendSI vs ids).rows (s.appendSI vs ids).cols
        e.2 = some (r, c, G) ∧ fbox r c F = fbox r c G)
    (he : s.Extra A) : (s.appendSI vs ids).Extra (s.extendA A vs) := by
  intro e hmem
  rcases List.mem_append.1 hmem with h | h
  · obtain ⟨r, c, F, G, h1, h2, h3⟩ := he e h
    have hk := hB.extra e h
    have tok : ∀ ts, (∀ k ∈ tokSlots ts, k < s.mats.length) →
        mres (fOps ((s.appendSI vs ids).mat (s.extendA A vs))) (s.appendSI vs ids).rows
          (s.appendSI vs ids).cols ts = mres (fOps (s.mat A)) s.rows s.cols ts := fun ts hts =>
      mres_congr (fOps ((s.appendSI vs ids).mat (s.extendA A vs))) (fOps (s.mat A)) (s.appendSI vs ids).rows s.rows
        (s.appendSI vs ids).cols s.cols rfl rfl rfl rfl rfl rfl ts fun t ht h0 => by
        have hlt : t.2.1 < s.mats.length := hts _ (List.mem_filterMap.2 ⟨t, ht, by simp [h0]⟩)
        exact ⟨mat_lt A hlt, rows_lt hlt, cols_lt hlt⟩
    refine ⟨r, c, F, G, ?_, ?_, h3⟩
    · rw [tok e.1 fun k hk' => hk k (List.mem_append_left _ hk')]
      exact h1
    · rw [tok e.2 fun k hk' => hk k (List.mem_append_right _ hk')]
      exact h2
  · exact hnew e h

/-! ### The symbolic projections -/

section Proj

variable (hL : ∀ c i, i < s.kdim → s.actLIdx c i < s.mats.length)
  (hR : ∀ c i, i < s.kdim → s.actRIdx c i < s.mats.length)

include hL in
theorem sL1_append {c i : ℕ} (hi : i < s.kdim) :
    (s.appendSI vs ids).sL1 (s.appendSI vs ids).mvar c i = s.sL1 s.mvar c i := by
  unfold Shape.sL1
  rw [show (s.appendSI vs ids).actLIdx c i = s.actLIdx c i from rfl, mvar_lt (hL c i hi)]
  rfl

include hR in
theorem sR1_append {c i : ℕ} (hi : i < s.kdim) :
    (s.appendSI vs ids).sR1 (s.appendSI vs ids).mvar c i = s.sR1 s.mvar c i := by
  unfold Shape.sR1
  rw [show (s.appendSI vs ids).actRIdx c i = s.actRIdx c i from rfl, mvar_lt (hR c i hi)]
  rfl

include hL in
theorem sLl_append {i : ℕ} (hi : i < s.kdim) :
    ∀ l, (s.appendSI vs ids).sLl (s.appendSI vs ids).mvar l i = s.sLl s.mvar l i
  | [] => rfl
  | [c] => sL1_append hL hi
  | c :: d :: l => by
    simp only [Shape.sLl]
    rw [sL1_append hL hi]
    rfl

include hR in
theorem sRl_append {i : ℕ} (hi : i < s.kdim) :
    ∀ l, (s.appendSI vs ids).sRl (s.appendSI vs ids).mvar l i = s.sRl s.mvar l i
  | [] => rfl
  | [c] => sR1_append hR hi
  | c :: d :: l => by
    simp only [Shape.sRl]
    rw [sRl_append hi (d :: l)]
    rfl

include hL hR in
theorem sP_append : ∀ l, (s.appendSI vs ids).sP (s.appendSI vs ids).mvar l = s.sP s.mvar l
  | [] => rfl
  | [c] => rfl
  | c :: d :: l => by
    simp only [Shape.sP]
    rw [sP_append (d :: l)]
    refine congrArg (sumS _ _) (List.map_congr_left fun i hi => ?_)
    have hi' : i < s.kdim := List.mem_range.1 hi
    rw [sR1_append hR hi', sLl_append hL hi']
    rfl

include hL hR in
theorem swl_append (lW lY lZ : List ℕ) (G : SM) :
    (s.appendSI vs ids).swl (s.appendSI vs ids).mvar lW lY lZ G = s.swl s.mvar lW lY lZ G := by
  unfold Shape.swl Shape.stens
  rw [sP_append hL hR, sP_append hL hR]
  rfl

end Proj

/-! ### The formulas of the symmetry and of the requests -/

theorem gl'_append (X : Word (s.Sym ⊕ s.Rem)) : (s.appendSI vs ids).gl' X = s.gl' X := by
  show wcode (s.appendSI vs ids).gc X = wcode s.gc X
  rw [gc_append]

theorem eqOne_append (o1 o2 : Option (EW × EW × SM)) :
    (s.appendSI vs ids).eqOne o1 o2 = s.eqOne o1 o2 := by
  rcases o1 with _ | ⟨U, V, S⟩ <;> rcases o2 with _ | ⟨U', V', T⟩ <;> rfl

/-- A membership formula depends only on the values of its maps. -/
theorem memF_congr_eval {r c : ℕ} {S S' : SM} {Ts Ts' : List SM} {y : ℕ → ℝ} (hS : SM.eval y S = SM.eval y S')
    (hT : Ts.map (SM.eval y) = Ts'.map (SM.eval y)) : (memF r c S Ts).Holds y ↔ (memF r c S' Ts').Holds y := by
  have hlen : Ts.length = Ts'.length := by simpa using congrArg List.length hT
  have hget : ∀ t, SM.eval y (Ts.getD t []) = SM.eval y (Ts'.getD t []) := by
    intro t
    have h := congrArg (fun l => l.getD t 0) hT
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map] at h ⊢
    rcases h1 : Ts[t]? with _ | a <;> rcases h2 : Ts'[t]? with _ | b <;> simp_all [eval_nil]
  rw [holds_memF, holds_memF, hS, hlen]
  simp only [hget]

theorem forall₂_pair {α β γ : Type*} {R₁ : α → β → Prop} {R₂ : α → γ → Prop} {E : List α} {L₁ : List β}
    {L₂ : List γ} (h₁ : List.Forall₂ R₁ E L₁) (h₂ : List.Forall₂ R₂ E L₂) :
    List.Forall₂ (fun b c => ∃ a, R₁ a b ∧ R₂ a c) L₁ L₂ := by
  induction h₁ generalizing L₂ with
  | nil => cases h₂; exact .nil
  | cons h _ ih =>
    cases h₂ with
    | cons h' hs' => exact .cons ⟨_, h, h'⟩ (ih hs')

theorem exists_of_forall₂_left {β γ : Type*} {R : β → γ → Prop} {L₁ : List β} {L₂ : List γ}
    (h : List.Forall₂ R L₁ L₂) : ∀ b ∈ L₁, ∃ c ∈ L₂, R b c := by
  induction h with
  | nil => intro b hb; exact absurd hb List.not_mem_nil
  | cons h _ ih =>
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨c, hc, h'⟩ := ih b hb
      exact ⟨c, List.mem_cons_of_mem _ hc, h'⟩

/-- **The formula of a membership at two blocks** carries over to blocks of the same words and values. -/
theorem memBlk_append (hL : ∀ c i, i < s.kdim → s.actLIdx c i < s.mats.length)
    (hR : ∀ c i, i < s.kdim → s.actRIdx c i < s.mats.length) {y : ℕ → ℝ} {lX lY : List ℕ} {S : SM}
    {q q' p p' : Option s.Rem × Word s.Sym × SM}
    (h1 : q.1 = p.1) (h2 : q.2.1 = p.2.1) (h3 : SM.eval y q.2.2 = SM.eval y p.2.2)
    (h1' : q'.1 = p'.1) (h2' : q'.2.1 = p'.2.1) (h3' : SM.eval y q'.2.2 = SM.eval y p'.2.2)
    (hT : ∀ i j U V, ((s.appendSI vs ids).shterms (s.appendSI vs ids).mvar i j U V).map (SM.eval y) =
      (s.shterms s.mvar i j U V).map (SM.eval y)) :
    ((s.appendSI vs ids).memBlk (s.appendSI vs ids).mvar lX lY S q q').Holds y ↔
      (s.memBlk s.mvar lX lY S p p').Holds y := by
  obtain ⟨i, U, F⟩ := q
  obtain ⟨i', U', F'⟩ := p
  obtain ⟨j, V, G⟩ := q'
  obtain ⟨j', V', G'⟩ := p'
  dsimp only at h1 h2 h3 h1' h2' h3'
  subst h1 h2 h1' h2'
  unfold Shape.memBlk Shape.lmemF Shape.memAt
  simp only [rl_append, swl_append hL hR]
  exact memF_congr_eval (by simp only [Shape.scomp, Shape.sadj, eval_mulS, eval_adjS, h3, h3']; rfl)
    (hT i j U V)

theorem oevS_evS {s : Shape} (y : ℕ → ℝ) (o : Option (Word s.Sym × Word s.Sym × SM)) :
    oevS y o = Model.evS y o := rfl

/-- **The checks of the symmetry carry over.** -/
theorem sym_append (hL : ∀ c i, i < s.kdim → s.actLIdx c i < s.mats.length)
    (hR : ∀ c i, i < s.kdim → s.actRIdx c i < s.mats.length) (hB : SlotsBelow s g s.mats.length) (hpos : 0 < s.nsym → 0 < s.mats.length)
    (hS : M.SlotsRead) (hsym : s.SymChecks A) : (s.appendSI vs ids).SymChecks (s.extendA A vs) := by
  have hgen := allSym_lt hB hpos
  intro y Ms hMs φ hφ
  let Ms₀ : ℕ → SM := fun k => if k < s.mats.length then Ms k else []
  have hM0 : ∀ k, SM.eval y (Ms₀ k) = s.mat A k := fun k => by
    by_cases hk : k < s.mats.length
    · simp only [Ms₀, hk, ↓reduceIte]
      rw [hMs k, mat_lt A hk]
    · simp only [Ms₀, hk, ↓reduceIte]
      rw [eval_nil, mat_ge A hk]
  have h0 := hsym y Ms₀ hM0
  have hS' := slotsRead_append (vs := vs) (ids := ids) (hact := hL) (hactR := hR) hB hpos hS
  have hst : ∀ t, oevS y ((s.appendSI vs ids).stvTok Ms t) = oevS y (s.stvTok Ms₀ t) := by
    intro t
    rw [Shape.stvTok_eq, Shape.stvTok_eq, Shape.oevS_map_encE, Shape.oevS_map_encE]
    rcases decT t with _ | u
    · simp only [Option.bind_none, oevS, Option.map_none]
    · have e1 := (appendModel (vs := vs) (ids := ids) M hL hR).eval_stv hMs hS' u
      have e2 := M.eval_stv hM0 hS u
      rw [tv_append hgen] at e1
      simp only [Option.bind_some]
      rw [oevS_evS, oevS_evS, e1, e2]
      rcases M.tv u with _ | ⟨U, V, φ⟩
      · simp only [Model.rdV, Option.map_none]
      · simp only [Model.rdV, Option.map_some]
        rfl
  have hφ' : φ ∈ (if s.nsym = 0 then [] else if s.nsym = 2 ∧ 2 ≤ s.symGens.length then
      s.symPairs.map ((s.appendSI vs ids).symOne Ms) else [RFormula.ff]) := hφ
  unfold Shape.symF at h0
  split_ifs at hφ' h0 with h1 h2
  · simp at hφ'
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hφ'
    have h := h0 _ (List.mem_map.2 ⟨q, hq, rfl⟩)
    unfold Shape.symOne at h ⊢
    rw [eqOne_append]
    exact (Shape.eqOne_congr (s := s) (hst q.1) (hst q.2)).2 h
  · exact absurd (h0 _ (List.mem_singleton.2 rfl)) (by simp [RFormula.Holds])

/-- **The formulas of the requests carry over.** -/
theorem tabSem_append (hL : ∀ c i, i < s.kdim → s.actLIdx c i < s.mats.length)
    (hR : ∀ c i, i < s.kdim → s.actRIdx c i < s.mats.length) (hB : SlotsBelow s g s.mats.length) (hpos : 0 < s.nsym → 0 < s.mats.length)
    (hD : Dt.Matches) (hc : M.ListedChecksAt Dt) (he : s.Extra A) (ha : s.ActionChecks A)
    (hsym : s.SymChecks A) (htab : TabSem s A g) : TabSem (s.appendSI vs ids) (s.extendA A vs) g := by
  have hgen := allSym_lt hB hpos
  intro y hMy _ _ _ φ hφ
  have hM0 : ∀ k, SM.eval y (s.mvar k) = s.mat A k := fun k => by
    by_cases hk : k < s.mats.length
    · rw [← mvar_lt (vs := vs) (ids := ids) hk, hMy k, mat_lt A hk]
    · rw [Shape.eval_mvar, mat_ge A hk, s.rows_eq_zero hk]
      funext i j
      simp [fbox]
  have h0 := htab y hM0 ((M.checks_iff hM0 hD).2 ⟨hc, he⟩) ha hsym
  have hS' := slotsRead_append (vs := vs) (ids := ids) (hact := hL) (hactR := hR) hB hpos hc.slots
  have hD' := matches_append (vs := vs) (ids := ids) (hact := hL) (hactR := hR) hB hpos hD
  have hT : ∀ i j U V, ((s.appendSI vs ids).shterms (s.appendSI vs ids).mvar i j U V).map (SM.eval y) =
      (s.shterms s.mvar i j U V).map (SM.eval y) := fun i j U V => by
    rw [(appendModel (vs := vs) (ids := ids) M hL hR).eval_shterms hMy hS' i j U V,
      M.eval_shterms hM0 hc.slots i j U V, hterms_append hB hgen]
    rfl
  obtain ⟨p, hp, hφ⟩ := List.mem_flatMap.1 hφ
  have hp0 : ∀ φ ∈ s.memOneF s.mvar (unpackRequest p), φ.Holds y :=
    fun φ h => h0 φ (List.mem_flatMap.2 ⟨p, hp, h⟩)
  have hres : mres (sOps (s.appendSI vs ids).mvar) (s.appendSI vs ids).rows (s.appendSI vs ids).cols
      (unpackRequest p).2.2 = mres (sOps s.mvar) s.rows s.cols (unpackRequest p).2.2 := by
    refine mres_congr (sOps (s.appendSI vs ids).mvar) (sOps s.mvar) (s.appendSI vs ids).rows s.rows
      (s.appendSI vs ids).cols s.cols rfl rfl rfl rfl rfl rfl _ fun t ht ht0 => ?_
    obtain ⟨a, ha', rfl⟩ := List.mem_map.1 ht
    have hk := hB.mems p hp a ha' ht0
    exact ⟨mvar_lt hk, rows_lt hk, cols_lt hk⟩
  unfold Shape.memOneF at hφ hp0
  rw [hres] at hφ
  rcases hm : mres (sOps s.mvar) s.rows s.cols (unpackRequest p).2.2 with _ | S
  · simp only [hm] at hp0
    exact absurd (hp0 _ (List.mem_singleton.2 rfl)) (by simp [RFormula.Holds])
  · simp only [hm] at hφ hp0
    obtain ⟨q, hq, hφ⟩ := List.mem_flatMap.1 hφ
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hφ
    have c1 := exists_of_forall₂_left (forall₂_pair
      ((appendModel (vs := vs) (ids := ids) M hL hR).eval_senc hMy hD'
        ((s.appendSI vs ids).canonG (unpackRequest p).1) none .empty)
      (M.eval_senc hM0 hD (s.canonG (unpackRequest p).1) none .empty)) q hq
    have c2 := exists_of_forall₂_left (forall₂_pair
      ((appendModel (vs := vs) (ids := ids) M hL hR).eval_senc hMy hD'
        ((s.appendSI vs ids).canonG (unpackRequest p).2.1) none .empty)
      (M.eval_senc hM0 hD (s.canonG (unpackRequest p).2.1) none .empty)) q' hq'
    obtain ⟨p₁, hp₁, a, ⟨r1, r2, r3⟩, ⟨r1', r2', r3'⟩⟩ := c1
    obtain ⟨p₂, hp₂, a', ⟨u1, u2, u3⟩, ⟨u1', u2', u3'⟩⟩ := c2
    have h := hp0 _ (List.mem_flatMap.2 ⟨p₁, hp₁, List.mem_map.2 ⟨p₂, hp₂, rfl⟩⟩)
    rw [gl'_append, gl'_append]
    exact (memBlk_append hL hR (r1.symm.trans r1') (r2.symm.trans r2') (r3.trans r3'.symm)
      (u1.symm.trans u1') (u2.symm.trans u2') (u3.trans u3'.symm) hT).2 h

/-! ### The tests of a valid certificate -/

theorem slot_lt_of_mem {N : ℕ} (hB : SlotsBelow s g N) {k : ℕ} {ts : List MTok} (h : ([(0, k, 0)], ts) ∈ s.extra) :
    k < N :=
  hB.extra _ h k (by simp [tokSlots])

/-- The slots of the tests at a rows layout with passing block checks lie below `N`. -/
theorem testsAt_lt {N : ℕ} (hB : SlotsBelow s g N) {L : RowsLayout} (hblk : blkOK s L = true)
    (pairs : List ((ℕ × ℕ) × (ℕ × ℕ))) : ∀ t ∈ testsAtFn s L pairs, t.2.1.1 < N ∧ t.2.1.2 < N := by
  have hall : ∀ e ∈ blkReq s L, e ∈ s.extra := by
    unfold blkOK at hblk
    simp only [Bool.and_eq_true, List.all_eq_true] at hblk
    exact fun e he => mem_of_memE (hblk.1.2 e (List.mem_append_left _ he))
  intro t ht
  unfold testsAtFn at ht
  obtain ⟨y, hy, ht⟩ := List.mem_flatMap.1 ht
  obtain ⟨p, hp, ht⟩ := List.mem_flatMap.1 ht
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ht
  refine ⟨slot_lt_of_mem hB (ts := tComp [(0, y.2.1, 0)] p.1.2.2) (hall _ ?_),
    slot_lt_of_mem hB (ts := tComp (tAdj q.1.2.2) [(0, L.1.2.1, 0)]) (hall _ ?_)⟩
  · unfold blkReq
    exact List.mem_append_left _
      (List.mem_flatMap.2 ⟨y, hy, List.mem_cons_of_mem _ (List.mem_map.2 ⟨p, hp, rfl⟩)⟩)
  · unfold blkReq
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨q, hq, rfl⟩))

/-- The column identity of a layout makes the further identities nonempty. -/
theorem extra_ne_of_blkOK {L : RowsLayout} (hblk : blkOK s L = true) : s.extra ≠ [] := by
  unfold blkOK at hblk
  simp only [Bool.and_eq_true, List.all_eq_true] at hblk
  have h := mem_of_memE (hblk.1.2 (colId L.1.2.1 (s.csz (s.gl' (s.canonG L.2.2.1))))
    (List.mem_append_left _ (by unfold blkReq; exact List.mem_append_right _ List.mem_cons_self)))
  exact List.ne_nil_of_mem h

theorem header_append (h : s.extra ≠ []) : (s.appendSI vs ids).header = s.header := by
  obtain ⟨e, rest, he⟩ := List.exists_cons_of_ne_nil h
  unfold Shape.header
  rw [Shape.extra_appendSI, he, List.cons_append]
  rcases e with ⟨_ | ⟨t, _⟩, _⟩ <;> rfl

theorem decSlot_append {ts : List MTok} (h : (decSlot s ts).isSome) :
    decSlot (s.appendSI vs ids) ts = decSlot s ts := by
  unfold decSlot at h ⊢
  have hi : s.extra.findIdx (slotIdOf ts) < s.extra.length := by
    by_contra hn
    simp [hn] at h
  have hi' : s.extra.findIdx (slotIdOf ts) < (s.extra ++ ids).length :=
    Nat.lt_of_lt_of_le hi (by simp)
  simp only [Shape.extra_appendSI, List.findIdx_append, hi, hi', ↓reduceIte]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem decEntsAt_withMEQ' (m : List (ℕ × ℕ × Option (List (List NumC)))) (e : List (List MTok × List MTok))
    (qs : List (List ℕ × List ℕ × List (List ℕ))) (bas la lY : List ℕ) (ℓ r i k : ℕ) (p q : List ℕ) :
    decEntsAt (s.withMEQ m e qs) g bas la lY ℓ r i k p q = decEntsAt s g bas la lY ℓ r i k p q := by
  simp only [decEntsAt, encBlocks_withMEQ]
  rfl

theorem decEntsLay_append (lay : Cols.ColsLayout) :
    decEntsLay (s.appendSI vs ids) g lay = decEntsLay s g lay := by
  rw [show s.appendSI vs ids = s.withMEQ (s.mats ++ vs.map DSlot.entry) (s.extra ++ ids) s.queries from rfl]
  simp only [decEntsLay, decEnts, decEntsAt_withMEQ']
  rfl

end AppendSI

/-- **The slots of linear tests lie below `N`**: the two decoding slots of each test. -/
def TestsBelow (ts : List TestSpec) (N : ℕ) : Prop := ∀ t ∈ ts, t.2.1.1 < N ∧ t.2.1.2 < N

open AppendSI SymPlGH.Decision.Branch

/-- **The slots of the tests of a valid certificate** of the sorted odd branch lie below the appended slots: they are
named by its further identities. -/
theorem testsBelow_oddTests {s : Shape} {g : GPart} {c : SheetCode} {w : PrimCert}
    {more : SheetCode → PrimCert → Shape → Cols.ColsLayout → Ids} (hB : SlotsBelow s g s.mats.length)
    (hv : oddRV more c w s g = true) : TestsBelow (oddTests c w s g) s.mats.length := by
  unfold oddTests
  unfold oddRV at hv
  rcases hlay : s.layout Cols.ColsLayout with _ | lay
  · intro t ht
    simp at ht
  · simp only [hlay, Option.elim] at hv ⊢
    split_ifs at hv ⊢ with hg
    · unfold oddRVplain at hv
      simp only [Bool.and_eq_true] at hv
      exact testsAt_lt hB hv.1.2 _
    · unfold oddRVbrg decOK at hv
      simp only [Bool.and_eq_true, List.all_eq_true] at hv
      have hall := hv.2.2
      intro t ht
      unfold decTests at ht
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 ht
      have h3 := hall e he
      obtain ⟨⟨-, h1⟩, h2⟩ := h3
      obtain ⟨k1, hk1⟩ := Option.isSome_iff_exists.1 h1
      obtain ⟨k2, hk2⟩ := Option.isSome_iff_exists.1 h2
      simp only [hk1, hk2, Option.getD_some]
      exact ⟨slot_lt_of_mem hB (decSlot_mem hk2), slot_lt_of_mem hB (decSlot_mem hk1)⟩

/-- **The tests of the sorted odd branch** at a valid certificate with appended slots and identities are those of
the certificate. -/
theorem oddTests_appendSI {s : Shape} {g : GPart} {vs : List DSlot} {ids : List (List MTok × List MTok)}
    {c : SheetCode} {w : PrimCert} {more : SheetCode → PrimCert → Shape → Cols.ColsLayout → Ids}
    (hv : oddRV more c w s g = true) : oddTests c w (s.appendSI vs ids) g = oddTests c w s g := by
  unfold oddRV at hv
  rcases hlay : s.layout Cols.ColsLayout with _ | lay
  · simp [hlay] at hv
  · simp only [hlay, Option.elim] at hv
    have hne : s.extra ≠ [] := by
      split_ifs at hv with hg
      · unfold oddRVplain at hv
        simp only [Bool.and_eq_true] at hv
        exact extra_ne_of_blkOK hv.1.2
      · unfold oddRVbrg blkSzOK at hv
        simp only [Bool.and_eq_true, List.all_eq_true] at hv
        exact List.ne_nil_of_mem (mem_of_memE (hv.1.1.2 _ (List.mem_append_right _ List.mem_cons_self)))
    have hlay' : (s.appendSI vs ids).layout Cols.ColsLayout = some lay := by
      unfold Shape.layout
      rw [header_append hne]
      exact hlay
    unfold oddTests
    simp only [hlay, hlay', Option.elim]
    split_ifs with hg
    · rw [show s.appendSI vs ids = s.withMEQ (s.mats ++ vs.map DSlot.entry) (s.extra ++ ids) s.queries from rfl,
        testsAtFn_withMEQ]
    · simp only [hg, ↓reduceIte] at hv
      unfold oddRVbrg decOK at hv
      simp only [Bool.and_eq_true, List.all_eq_true] at hv
      unfold decTests
      rw [decEntsLay_append]
      refine List.map_congr_left fun e he => ?_
      obtain ⟨⟨-, h1⟩, h2⟩ := hv.2.2 e he
      rw [decSlot_append h1, decSlot_append h2]

/-- **The sentence of a certificate with appended slots and further identities** (Theorem 44.4, (VB2)): passing data
in a model of the certificate, whose slots read below the appended ones, with linear tests reading below them and
the formulas of the requests, give a success of the sentence of the shape with the appended slots, which carry no
constants, and the appended identities, which hold at the appended matrices. -/
theorem compileVT_appendSI {s : Shape} {g : GPart} {vs : List DSlot} {ids : List (List MTok × List MTok)}
    {L : List ℝ} {A : ℕ → FM} (hB : SlotsBelow s g s.mats.length) (hvs : ∀ h ∈ vs, Boxed h.1 h.2.1 h.2.2.2)
    (hlit : ∀ h ∈ vs, h.2.2.1 = none) (ts : List TestSpec) (hts : TestsBelow ts s.mats.length)
    (hb : ∀ k, Boxed (s.rows k) (s.cols k) (A k)) (hl : s.Lits L A) (he : s.Extra A)
    (ha : s.ActionChecks A) (hsym : s.SymChecks A) (M : Model s A) {Dt : M.WData} (hD : Dt.Matches)
    (hc : M.ListedChecksAt Dt) (hr : M.ReplicaAt ts) (htab : TabSem s A g)
    (hnew : ∀ e ∈ ids, ∃ (r c : ℕ) (F G : FM),
      mres (fOps ((s.appendSI vs ids).mat (s.extendA A vs))) (s.appendSI vs ids).rows (s.appendSI vs ids).cols
        e.1 = some (r, c, F) ∧
      mres (fOps ((s.appendSI vs ids).mat (s.extendA A vs))) (s.appendSI vs ids).rows (s.appendSI vs ids).cols
        e.2 = some (r, c, G) ∧ fbox r c F = fbox r c G) :
    ((s.appendSI vs ids).compileVT ts g).Holds (envOf L) := by
  have hpos : 0 < s.nsym → 0 < s.mats.length := pos_of_nsym hB hsym
  have hL : ∀ c i, i < s.kdim → s.actLIdx c i < s.mats.length := fun c i hi =>
    getD_getD_lt hB.actL (pos_of_kdim ha (by omega)) c i
  have hR : ∀ c i, i < s.kdim → s.actRIdx c i < s.mats.length := fun c i hi =>
    getD_getD_lt hB.actR (pos_of_kdim ha (by omega)) c i
  exact Shape.compileVT_of_listed _ ts g L (boxed_append hvs hb) (lits_append hlit hl) (extra_append hB hnew he)
    (action_append hL hR ha) (sym_append hL hR hB hpos hc.slots hsym) (appendModel M hL hR)
    (matches_append (Dt := Dt) hB hpos hD) (listedChecks_append hB hpos hc) (replica_append hB hpos hts hr)
    (tabSem_append hL hR hB hpos hD hc he ha hsym htab)

end SymPlGH.Paper.PrintedRows
