module

public import SymPlGH.Paper.OddMomentCertificateCalcIso
public import SymPlGH.Paper.SpanningDiagrams
public import SymPlGH.Decision.Compile.Bal.Univ.SymComplete
public import SymPlGH.Decision.Compile.Bal.Univ.SymDecode
public import SymPlGH.Decision.Compile.Bal.SlotData
public import SymPlGH.Decision.Even.CertRead
public import SymPlGH.Decision.Even.Exist.Scalar
public import SymPlGH.Decision.Even.Exist.NatRead

/-!
# The exchangeable wires of a calculus as a shape, and its model

Section 43.2, proof of Lemma 43.1. The exchangeable wires of the data (M2), with their cups, exchanges
and further tensors, form a shape (`Calc.calcShape`) with the matrices `Calc.calcA`: the two
exchangeable wires as its symmetric letters, no numbering (the reference `ℂ`, acting by identities),
the cups first, the further tensors, and the exchanges as its swaps. Its lists are those of (M4)
(`Calc.univQ_calcShape`). The model of the shape read from its slots (`Calc.cM`) has a trivial
reference, its maps are read as flat matrices, and every listed matrix is a reading between its
words (`Calc.slotsRead`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMomentCertificate

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Even SymPlGH.Decision.Even.Cert SymPlGH.Decision.Even.Exist SymPlGH.Decision.Run
open scoped BigOperators

namespace Calc

variable (K : Calc)

/-- The words of the further tensor numbered `k`. -/
def ft (k : ℕ) : List Bool × List Bool × FM := K.ftens.getD k ([], [], 0)

/-- The matrices of the shape: `0, 1, 2` the identities of the reference and of the two wires, `3, 4`
the cups, `5 + 2a + b` the exchange `X_a X_b → X_b X_a`, `9 + k` the further tensor `k`. -/
def calcA (k : ℕ) : FM :=
  if k = 0 then fid 1 else if k = 1 then fid (K.dX false) else if k = 2 then fid (K.dX true)
  else if k = 3 then K.cup false else if k = 4 then K.cup true
  else if k < 9 then K.exch (decide ((k - 5) / 2 = 1)) (decide ((k - 5) % 2 = 1))
  else (K.ft (k - 9)).2.2

/-- The sizes of the exchange `X_a X_b → X_b X_a`. -/
def exSz (a b : Bool) : ℕ × ℕ × Option (List (List NumC)) := (K.dX b * K.dX a, K.dX a * K.dX b, none)

/-- The sizes of the matrices of the shape. -/
def calcMats : List (ℕ × ℕ × Option (List (List NumC))) :=
  [(1, 1, none), (K.dX false, K.dX false, none), (K.dX true, K.dX true, none),
    (K.dX false * K.dX true, 1, none), (K.dX true * K.dX false, 1, none),
    K.exSz false false, K.exSz false true, K.exSz true false, K.exSz true true] ++
  (List.range K.ftens.length).map fun k => (K.xsz (K.ft k).2.1, K.xsz (K.ft k).1, none)

/-- The symmetric generators of the shape: the cups, then the further tensors. -/
def calcSym : List (List ℕ × List ℕ × ℕ) :=
  (wtok [], wtok [false, true], 3) :: (wtok [], wtok [true, false], 4) ::
    (List.range K.ftens.length).map fun k => (wtok (K.ft k).1, wtok (K.ft k).2.1, 9 + k)

/-- **The shape of the exchangeable wires.** -/
def calcShape : Bal.Shape :=
  ([K.dX false, K.dX true], 2, K.calcMats, [[5, 6], [7, 8]], [], [], [], K.calcSym, [], [], [], 1,
    [[0], [1], [2]], [[0], [1], [2]])

theorem cs_nsym : K.calcShape.nsym = 2 := rfl
theorem cs_kdim : K.calcShape.kdim = 1 := rfl
theorem cs_dim0 : K.calcShape.dim 0 = K.dX false := rfl
theorem cs_dim1 : K.calcShape.dim 1 = K.dX true := rfl
theorem cs_nrem : K.calcShape.nrem = 0 := rfl

theorem cs_cdim (c : ℕ) : K.calcShape.cdim c =
    if c = 0 then 1 else if c = 1 then K.dX false else if c = 2 then K.dX true else 0 := by
  rcases c with _ | _ | _ | c
  · rfl
  · rfl
  · rfl
  · simp [Bal.Shape.cdim, Bal.Shape.dim, Bal.Shape.dims, calcShape]

theorem cs_actL (c : ℕ) : K.calcShape.actLIdx c 0 = if c < 3 then c else 0 := by
  rcases c with _ | _ | _ | c <;> simp [Bal.Shape.actLIdx, Bal.Shape.actL, calcShape]

theorem cs_actR (c : ℕ) : K.calcShape.actRIdx c 0 = if c < 3 then c else 0 := by
  rcases c with _ | _ | _ | c <;> simp [Bal.Shape.actRIdx, Bal.Shape.actR, calcShape]

theorem fbox_fid_self (n : ℕ) : fbox n n (fid n) = fid n := fbox_of_boxed (boxed_fid n)

theorem cs_act_fid (c : ℕ) : fbox (K.calcShape.cdim c) (K.calcShape.cdim c)
    (K.calcShape.mat K.calcA (if c < 3 then c else 0)) = fid (K.calcShape.cdim c) := by
  rcases c with _ | _ | _ | c
  · show fbox 1 1 (fbox 1 1 (fid 1)) = fid 1
    rw [fbox_fid_self, fbox_fid_self]
  · show fbox (K.dX false) (K.dX false) (fbox (K.dX false) (K.dX false) (fid (K.dX false))) = fid (K.dX false)
    rw [fbox_fid_self, fbox_fid_self]
  · show fbox (K.dX true) (K.dX true) (fbox (K.dX true) (K.dX true) (fid (K.dX true))) = fid (K.dX true)
    rw [fbox_fid_self, fbox_fid_self]
  · rw [cs_cdim]
    simp only [show c + 3 ≠ 0 by omega, show c + 3 ≠ 1 by omega, show c + 3 ≠ 2 by omega, ite_false]
    funext i j
    simp [fbox, fid]

/-- **The reference is `ℂ`**, acting by identities. -/
theorem scalarRef : ScalarRef K.calcShape K.calcA where
  kdim := rfl
  actL c := by rw [cs_actL]; exact cs_act_fid K c
  actR c := by rw [cs_actR]; exact cs_act_fid K c

theorem actionChecks : K.calcShape.ActionChecks K.calcA := actionChecks_of_scalarRef K.scalarRef

/-- **The model of the shape**, read from its slots. -/
def cM : Model K.calcShape K.calcA := Bal.Shape.slotModel K.actionChecks

/-- **The model has a trivial reference.** -/
theorem cM_triv : TrivFlat K.cM.r where
  fP l := by
    rcases l with _ | ⟨c, l⟩
    · exact SymPlGH.Decision.Even.Shape.slotModel_fP_nil K.actionChecks rfl
    · exact SymPlGH.Decision.Even.Model.fProgram_scalar K.cM K.scalarRef (Bal.Shape.slotModel_full K.actionChecks) (c :: l) (by simp)
  du := by rw [K.cM.u_eq, K.cM.dim_zero]; rfl
  lact X := SymPlGH.Decision.Even.Model.lact_scalar K.cM K.scalarRef (Bal.Shape.slotModel_full K.actionChecks) _
    (wflatU_ne_nil X.word)
  ract X := ract_scalar_list K.cM K.scalarRef (Bal.Shape.slotModel_full K.actionChecks) _
    (wflatU_ne_nil X.word)

/-! ### Words -/

/-- The letters of the shape are the two exchangeable wires. -/
abbrev S := K.calcShape.Sym

theorem wN_wS : ∀ W : Word ℕ, wN (K.calcShape.wS W) = sw W
  | .empty => rfl
  | .letter c => by
    show wN ((K.calcShape.decS c).elim Word.empty Word.letter) = Bal.wdec _ (.letter c)
    by_cases h : c < 2
    · have h' : c < K.calcShape.nsym := h
      rw [Bal.Shape.decS, dif_pos h']
      simp only [Bal.wdec, if_pos h]; rfl
    · have h' : ¬ c < K.calcShape.nsym := h
      rw [Bal.Shape.decS, dif_neg h']
      simp only [Bal.wdec, if_neg h]; rfl
  | .tensor U V => by
    show Word.tensor (wN (K.calcShape.wS U)) (wN (K.calcShape.wS V)) = _
    rw [wN_wS U, wN_wS V]; rfl

theorem sw_wN : ∀ W : Word K.S, sw (wN W) = wN W
  | .empty => rfl
  | .letter a => by
    have h2 : a.val < 2 := a.isLt
    show Bal.wdec _ (.letter a.val) = _
    simp only [Bal.wdec, if_pos h2]; rfl
  | .tensor U V => by
    show Word.tensor (sw (wN U)) (sw (wN V)) = _
    rw [sw_wN U, sw_wN V]; rfl

theorem wN_inj {W W' : Word K.S} (h : wN W = wN W') : W = W' := by
  have := congrArg K.calcShape.wS h
  rwa [wS_wN, wS_wN] at this

theorem cM_dim (c : ℕ) : K.cM.r.dim c = K.calcShape.cdim c := (Bal.Shape.slotModel_full K.actionChecks).dim c

/-- **The dimension of a word in the model.** -/
theorem osz_real : ∀ W : Word K.S, K.cM.r.osz (real K.cM.D W) = K.wsz (wN W)
  | .empty => osz_unit' K.cM_triv
  | .letter a => by
    show szL K.cM.r.dim (K.cM.r.ol (K.cM.D a)) = _
    rw [Model.ol_D]
    simp only [szL, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Nat.mul_one, cM_dim,
      Bal.Shape.scode, cs_cdim]
    rcases a with ⟨_ | _ | a, ha⟩
    · rfl
    · rfl
    · exfalso; simp [cs_nsym] at ha
  | .tensor U V => by
    show K.cM.r.osz (real K.cM.D U ⊗ real K.cM.D V) = _
    rw [osz_tensor' K.cM_triv, osz_real U, osz_real V]; rfl

theorem wsz_canonL : ∀ U : List Bool, K.wsz (Bal.canonL (U.map bnum)) = K.xsz U
  | [] => rfl
  | [b] => by cases b <;> simp [Bal.canonL, wsz, bnum, xsz, sz, ldim]
  | a :: b :: U => by
    have ih := wsz_canonL (b :: U)
    simp only [List.map_cons] at ih ⊢
    simp only [Bal.canonL, wsz]
    rw [ih]
    cases a <;> simp [bnum, xsz, sz, ldim]

theorem sw_canonL : ∀ U : List Bool, sw (Bal.canonL (U.map bnum)) = Bal.canonL (U.map bnum)
  | [] => rfl
  | [b] => by cases b <;> rfl
  | a :: b :: U => by
    have ih := sw_canonL (b :: U)
    simp only [List.map_cons] at ih ⊢
    show Word.tensor (sw (.letter (bnum a))) (sw (Bal.canonL (bnum b :: U.map bnum))) = _
    rw [ih]; cases a <;> rfl

theorem decW_wtok (U : List Bool) : decW (wtok U) = Bal.canonL (U.map bnum) := decW_encW _

theorem wsz_wtok (U : List Bool) : K.wsz (decW (wtok U)) = K.xsz U := by
  rw [decW_wtok, wsz_canonL]

theorem sw_wtok (U : List Bool) : sw (decW (wtok U)) = decW (wtok U) := by
  rw [decW_wtok, sw_canonL]

/-- The word of a string of exchangeable wires in the shape. -/
def cw (U : List Bool) : Word K.S := K.calcShape.canonS (wtok U)

theorem wN_cw (U : List Bool) : wN (K.cw U) = decW (wtok U) := by
  rw [cw, Bal.Shape.canonS, ← Bal.Shape.wS, wN_wS, sw_wtok]

theorem osz_cw (U : List Bool) : K.cM.r.osz (real K.cM.D (K.cw U)) = K.xsz U := by
  rw [osz_real, wN_cw, wsz_wtok]

/-! ### The map tests -/

theorem slotOK_of {X Y : K.cM.C} {k : ℕ} (hr : K.calcShape.rows k = K.cM.r.osz Y)
    (hc : K.calcShape.cols k = K.cM.r.osz X) : K.cM.SlotOK X Y k := by
  refine ⟨hr, hc, exists_read_of_boxed K.cM_triv ?_⟩
  rw [← hr, ← hc]; exact boxed_fbox _ _ _

theorem osz_D (a : K.S) : K.cM.r.osz (K.cM.D a) = if a.val = 0 then K.dX false else K.dX true := by
  have h := osz_real K (.letter a)
  simp only [wN, wsz] at h
  rcases a with ⟨_ | _ | a, ha⟩
  · exact h
  · exact h
  · exfalso; simp [cs_nsym] at ha

theorem swapIdx_eq (a b : K.S) : K.calcShape.swapIdx a.val b.val = 5 + 2 * a.val + b.val := by
  rcases a with ⟨_ | _ | a, ha⟩ <;> rcases b with ⟨_ | _ | b, hb⟩ <;>
    first | rfl | (exfalso; simp [cs_nsym] at ha hb)

theorem swap_slot (a b : K.S) :
    K.cM.SlotOK (K.cM.D a ⊗ K.cM.D b) (K.cM.D b ⊗ K.cM.D a) (K.calcShape.swapIdx a.val b.val) := by
  rw [swapIdx_eq]
  rcases a with ⟨_ | _ | a, ha⟩ <;> rcases b with ⟨_ | _ | b, hb⟩ <;>
    (try (exfalso; simp [cs_nsym] at ha hb; done)) <;>
    exact slotOK_of K (by rw [osz_tensor' K.cM_triv]; simp only [osz_D]; rfl)
      (by rw [osz_tensor' K.cM_triv]; simp only [osz_D]; rfl)

theorem getD_range_map {α : Type} (n : ℕ) (f : ℕ → α) (d : α) {k : ℕ} (hk : k < n) :
    ((List.range n).map f).getD k d = f k := by
  rw [List.getD_eq_getElem _ _ (by simpa using hk)]; simp

theorem rows_ft {k : ℕ} (hk : k < K.ftens.length) :
    K.calcShape.rows (9 + k) = K.xsz (K.ft k).2.1 ∧ K.calcShape.cols (9 + k) = K.xsz (K.ft k).1 := by
  have h : K.calcShape.mats.getD (9 + k) (0, 0, none) = (K.xsz (K.ft k).2.1, K.xsz (K.ft k).1, none) := by
    show (K.calcMats).getD (9 + k) (0, 0, none) = _
    rw [calcMats, List.getD_append_right _ _ _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_sub_cancel_left]
    exact getD_range_map _ _ _ hk
  exact ⟨by rw [Bal.Shape.rows, h], by rw [Bal.Shape.cols, h]⟩

theorem canonS_pair' (a b : K.S) :
    K.calcShape.canonS (encW (.tensor (.letter a.val) (.letter b.val))) = .tensor (.letter a) (.letter b) :=
  Model.canonS_pair a b

theorem mem_calcSym {g : List ℕ × List ℕ × ℕ} (hg : g ∈ K.calcSym) :
    g = (wtok [], wtok [false, true], 3) ∨ g = (wtok [], wtok [true, false], 4) ∨
      ∃ k < K.ftens.length, g = (wtok (K.ft k).1, wtok (K.ft k).2.1, 9 + k) := by
  simp only [calcSym, List.mem_cons, List.mem_map, List.mem_range] at hg
  rcases hg with rfl | rfl | ⟨k, hk, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨k, hk, rfl⟩)

theorem cw_eq (U : List Bool) : K.calcShape.canonS (wtok U) = K.cw U := rfl

/-- **Every listed matrix is a reading between its words.** -/
theorem slotsRead : K.cM.SlotsRead where
  swap a b := swap_slot K a b
  remPass a l := l.elim0
  bmap b hb := by simp [Bal.Shape.bmaps, calcShape] at hb
  block i l := l.elim0
  symGen g hg := by
    simp only [Bal.Shape.allSym, List.mem_append] at hg
    rcases hg with hg | hg
    · rcases mem_calcSym K hg with rfl | rfl | ⟨k, hk, rfl⟩
      · refine slotOK_of K ?_ ?_
        · rw [cw_eq, osz_cw]; simp [xsz, sz, ldim, Bal.Shape.rows, Bal.Shape.mats, calcShape, calcMats]
        · rw [cw_eq, osz_cw]; rfl
      · refine slotOK_of K ?_ ?_
        · rw [cw_eq, osz_cw]; simp [xsz, sz, ldim, Bal.Shape.rows, Bal.Shape.mats, calcShape, calcMats]
        · rw [cw_eq, osz_cw]; rfl
      · refine slotOK_of K ?_ ?_
        · rw [cw_eq, osz_cw]; exact (rows_ft K hk).1
        · rw [cw_eq, osz_cw]; exact (rows_ft K hk).2
    · simp only [Bal.Shape.swapGens, List.mem_flatMap, List.mem_map, List.mem_range] at hg
      obtain ⟨a, ha, b, hb, rfl⟩ := hg
      have h := swap_slot K ⟨a, ha⟩ ⟨b, hb⟩
      rw [show (⟨a, ha⟩ : K.S).val = a from rfl, show (⟨b, hb⟩ : K.S).val = b from rfl] at h
      have e1 := canonS_pair' K ⟨a, ha⟩ ⟨b, hb⟩
      have e2 := canonS_pair' K ⟨b, hb⟩ ⟨a, ha⟩
      simp only at e1 e2
      dsimp only
      rw [e1, e2]
      exact h
  catGen g hg := by simp [Bal.Shape.catGens, calcShape] at hg

/-! ### The shape is symmetric, and its lists are those of (M4) -/

theorem calcShape_symShapeOK (h : K.dX false = K.dX true) : K.calcShape.SymShapeOK := by
  refine ⟨rfl, by simp [calcShape, Bal.Shape.symGens, calcSym], h, ?_, ?_⟩
  · simp [calcShape, Bal.Shape.allSym, Bal.Shape.symGens, calcSym, wtok, bnum, Bal.canonL, decW_encW,
      Univ.wB, Bal.wdec, Univ.lb]
  · simp [calcShape, Bal.Shape.allSym, Bal.Shape.symGens, calcSym, wtok, bnum, Bal.canonL, decW_encW,
      Univ.wB, Bal.wdec, Univ.lb]

theorem ugens_eq_of {s s' : Bal.Shape} (h₁ : s.allSym.map (fun g => (g.1, g.2.1)) = s'.allSym.map (fun g => (g.1, g.2.1)))
    (h₂ : s.symGens.length = s'.symGens.length) : s.ugens = s'.ugens := by
  have hl : s.allSym.length = s'.allSym.length := by
    have := congrArg List.length h₁; simpa using this
  unfold Bal.Shape.ugens Bal.Shape.ukind
  rw [hl, h₂]
  refine List.map_congr_left fun k _ => ?_
  have e : ∀ (l : List (List ℕ × List ℕ × ℕ)), ((l.getD k ([], [], 0)).1, (l.getD k ([], [], 0)).2.1) =
      (l.map (fun g => (g.1, g.2.1))).getD k ([], []) := by
    intro l
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    rcases l[k]? with _ | g <;> rfl
  have e1 := e s.allSym
  have e2 := e s'.allSym
  rw [h₁] at e1
  have := e1.trans e2.symm
  simp only [Prod.mk.injEq] at this
  rw [this.1, this.2]

theorem map_range_getD {α β : Type} (l : List α) (d : α) (f : α → β) :
    (List.range l.length).map (fun k => f (l.getD k d)) = l.map f := by
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by simpa using h1)]

/-- **The lists of the shape are the lists of (M4).** -/
theorem univQ_calcShape (h : K.dX false = K.dX true) (u v : List ℕ) :
    K.calcShape.univQ u v = K.intShape.univQ u v := by
  have h0 : K.calcShape.symOKb = K.intShape.symOKb := by
    rw [(Bal.Shape.symOKb_iff _).2 (K.calcShape_symShapeOK h), (Bal.Shape.symOKb_iff _).2 (K.intShape_symShapeOK h)]
  have h1 : K.calcShape.dim 0 = K.intShape.dim 0 := by
    show K.dX false = ([K.dX false, K.dX true] : List ℕ).getD 0 0; rfl
  have h2 : K.calcShape.kdim = K.intShape.kdim := by
    show (1 : ℕ) = 1; rfl
  have h3 : K.calcShape.ugens = K.intShape.ugens := by
    refine ugens_eq_of ?_ ?_
    · simp only [Bal.Shape.allSym, List.map_append]
      congr 1
      · show (K.calcSym).map _ = (_ :: _ :: K.ftens.map _).map _
        simp only [calcSym, List.map_cons, List.map_map]
        congr 2
        exact map_range_getD K.ftens ([], [], 0) (fun t => (wtok t.1, wtok t.2.1))
    · simp [Bal.Shape.symGens, calcShape, calcSym, intShape]
  exact SpanningDiagrams.univQ_congr (s := K.calcShape) (s' := K.intShape) h0 h1 h2 h3 u v

end Calc

end SymPlGH.Paper.OddMomentCertificate
