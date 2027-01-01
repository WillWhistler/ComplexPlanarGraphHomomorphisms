module

public import SymPlGH.Decision.Compile.Bal.OddPal.ColsCheck
public import SymPlGH.Decision.Compile.Bal.ColsCert
public import SymPlGH.Decision.Compile.Bal.OddPal.CertSpan
public import SymPlGH.Decision.Compile.Bal.OrdPal.CertDuals

/-!
# The carriers of the odd branch and the checks of a certificate in column form

See Section 44. The literal letters are the carriers `V` (`true`) and `V^∨`
(`false`) (`Bool ⊕ Empty`, each with the colours of the replica), with their coordinate duals (`carDu`); a carrier
is the literal letter of its index in a layout (`carIota`: `V` first). The sorts of the cyclic datum (`oddNL`,
`sortO`) are the letters of the literal palette, encoded in the carriers by the primitive states of
`OddPal/Carrier`. At a passing certificate in column form whose shape lists the palette of the cyclic datum, the
palette slots read as the replicated primitive states of their generators (`odd_pal_mat`), and the checks of the
branch (`oddColsCheck`) give:

* `odd_hw₀C`: the tested literal word is `V^{2h}`;
* `odd_hcupC`: the two carrier cups are listed cups whose slots read as the coordinate cups, the palette cups of
  `V_{L,1}` and `V_{L,-1}` (`cup_of_listed`);
* `odd_hcapC`: the carrier caps are physical literals, the adjoints of the images of the cups of the dual carriers.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option quotPrecheck false

namespace SymPlGH.Decision.Compile.Bal.OddPal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile SymPlGH.Decision.Diagram SymPlGH.Decision.Rows SymPlGH.Decision.Branch
open SymPlGH.Decision.Run
open SymPlGH.Decision.RealTest (envOf)
open SymPlGH.Decision.Compile.Bal.OrdPal (LPh primsOn BaseP GenL fullOn letterOn cupL ofFMOn toFM_ofFMOn
  osize_real card_rep instColNumRep)
open SymPlGH.Decision.Compile.Bal.RowsCert SymPlGH.Decision.Compile.Bal.RowsEnc
open SymPlGH.Decision.Compile.Bal.RowsCoh SymPlGH.Decision.Compile.Bal.Cols
open SymPlGH.Decision.Spaces.Pair (wmap)

/-! ### Coordinate duals -/

section Duals

variable {Col : Type} [Fintype Col] [DecidableEq Col] [ColNum Col] [Nonempty Col]
variable {L : Type} {nL : L → ℕ}

local notation "q" => Fintype.card Col

/-- **The snake identity of a weighted coordinate cup** on a letter and a second letter of the same size. -/
theorem snake_cupFlat₂ (a b : L) (ha : nL a = q) (hb : nL b = q) (w : Col → ℂ) (hw : ∀ c, star (w c) * w c = 1) :
    (λ_ (letterOn L nL a)).inv ≫
      (ofFMOn (flat (C := Col) 2 0 (cupL w)) : 𝟙_ _ ⟶ letterOn L nL a ⊗ letterOn L nL b) ▷ letterOn L nL a ≫
      (α_ _ _ _).hom ≫
      letterOn L nL a ◁ (ofFMOn (fadj (q ^ 2) (q ^ 0) (flat (C := Col) 2 0 (cupL w))) :
        letterOn L nL b ⊗ letterOn L nL a ⟶ 𝟙_ _) ≫
      (ρ_ (letterOn L nL a)).hom = 𝟙 _ := by
  apply toFM_injective
  have hs : osize (letterOn L nL a) = q ^ 1 := by rw [pow_one]; exact ha
  have hs' : osize (letterOn L nL b) = q ^ 1 := by rw [pow_one]; exact hb
  simp only [toFM_comp, toFM_whiskerRight, toFM_whiskerLeft, toFM_ofFMOn, toFM_leftUnitor_inv,
    toFM_associator_hom, toFM_rightUnitor_hom, toFM_id, osize_tensor, osize_unit, hs, hs']
  have e2 : q ^ 1 * q ^ 1 = q ^ 2 := by ring
  have e3 : q ^ 1 * q ^ 2 = q ^ 3 := by ring
  have e3' : q ^ 2 * q ^ 1 = q ^ 3 := by ring
  simp only [one_mul, mul_one, e2, e3, e3']
  rw [fadj_flat, fbox_of_boxed ((boxed_flat 0 2 _).mono (pow_zero _) rfl),
    fbox_of_boxed ((boxed_flat 2 0 _).mono rfl (pow_zero _))]
  rw [show fkron (q ^ 1) (q ^ 1) 1 (q ^ 2) = fkron (q ^ 1) (q ^ 1) (q ^ 0) (q ^ 2) by rw [pow_zero],
    show fkron (q ^ 2) 1 (q ^ 1) (q ^ 1) = fkron (q ^ 2) (q ^ 0) (q ^ 1) (q ^ 1) by rw [pow_zero]]
  have hK : Boxed (q ^ 1) (q ^ 3) (fkron (q ^ 1) (q ^ 1) (q ^ 0) (q ^ 2) (fid (q ^ 1))
      (flat (C := Col) 0 2 fun y x => star (cupL w x y))) := (boxed_fkron _ _ _ _ _ _).mono (by ring) (by ring)
  rw [fmul_fid_left hK, fmul_fid_right hK]
  rw [fid_flat, fkron_flat, fkron_flat]
  rw [fmul_flat, fmul_flat]
  refine flat_congr fun y x hy hx => ?_
  obtain ⟨c, rfl⟩ : ∃ c, y = [c] := by
    match y, hy with
    | [c], _ => exact ⟨c, rfl⟩
  obtain ⟨d, rfl⟩ : ∃ d, x = [d] := by
    match x, hx with
    | [d], _ => exact ⟨d, rfl⟩
  simp only [lsum_succ, lsum_zero, List.take, List.drop, List.cons.injEq, and_true, cupL]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  by_cases h : c = d
  · subst h; simpa using hw c
  · simp [h]

end Duals

variable (cc : CycCode) [NeZero cc.2.2.1]

local notation "hh" => 2 ^ (cc.1 + 1)
local notation "Col" => Fin (repDeg cc) → Fin cc.2.2.1
local notation "q" => Fintype.card (Fin (repDeg cc) → Fin cc.2.2.1)

/-- The letter sizes of the odd branch: every sort has the colours of the replica. -/
abbrev oddNL : OddSort (2 ^ (cc.1 + 1)) ⊕ Empty → ℕ := fun _ => Fintype.card (Fin (repDeg cc) → Fin cc.2.2.1)

/-- The sorts as letters of the word category. -/
abbrev sortO : OddSort (2 ^ (cc.1 + 1)) → OddSort (2 ^ (cc.1 + 1)) ⊕ Empty := Sum.inl

/-- The carrier sizes: the colours of the replica. -/
abbrev carNL : Bool ⊕ Empty → ℕ := fun _ => Fintype.card (Fin (repDeg cc) → Fin cc.2.2.1)

/-- **The coordinate duals of the carriers** (Section 44: the two carrier letters are `V = V_{L,1}`
and `V^∨ = V_{L,-1}`;
`V` is `true`): the coordinate cup and its adjoint. -/
def carDu : LetterDuals (letterOn (Bool ⊕ Empty) (carNL cc)) where
  dual := Sum.map not id
  cup _ := ofFMOn (flat (C := Fin (repDeg cc) → Fin cc.2.2.1) 2 0 (cupL fun _ => (1 : ℂ)))
  cap _ := ofFMOn (fadj (Fintype.card (Fin (repDeg cc) → Fin cc.2.2.1) ^ 2)
    (Fintype.card (Fin (repDeg cc) → Fin cc.2.2.1) ^ 0)
    (flat (C := Fin (repDeg cc) → Fin cc.2.2.1) 2 0 (cupL fun _ => (1 : ℂ))))
  snake y := snake_cupFlat₂ y (Sum.map not id y) rfl rfl _ fun _ => by simp

/-- **The literal letters of the carriers** in a layout: `V` first, `V^∨` second. -/
def carIota : Bool ⊕ Empty → ℕ := Sum.elim (fun b => bif b then 0 else 1) fun e => e.elim

/-! ### The palette of the shape -/

section Palette

variable {s : Shape} {A : ℕ → FM}

omit [NeZero cc.2.2.1] in
/-- The odd palette has one entry per generator. -/
theorem oddPal_length : (oddPal cc).length = (oddGens cc).length := by simp [oddPal]

omit [NeZero cc.2.2.1] in
/-- A shape passing the palette check stores the palette state of each generator. -/
theorem mats_oddPalette (hp : palOK (oddPal cc) s.view = true) {k : ℕ} (hk : k < (oddGens cc).length) :
    s.mats.getD k (0, 0, none) = ((oddPalState cc (oddGens cc)[k]).1, (oddPalState cc (oddGens cc)[k]).2.1,
      some (oddPalState cc (oddGens cc)[k]).2.2) := by
  have h : s.mats.take (oddPal cc).length = (oddPal cc).map fun x => (x.1, x.2.1, some x.2.2) :=
    Encodable.encode_injective (of_decide_eq_true hp)
  have hlen : k < (s.mats.take (oddPal cc).length).length := by
    rw [h, List.length_map, oddPal_length]; exact hk
  have e1 : s.mats.getD k (0, 0, none) = (s.mats.take (oddPal cc).length).getD k (0, 0, none) := by
    rw [List.getD_eq_getElem _ _ hlen, List.getElem_take, List.getD_eq_getElem]
  rw [e1]
  change (List.take (oddPal cc).length s.mats).getD k (0, 0, none) = _
  rw [show (List.take (oddPal cc).length s.mats) = (oddPal cc).map fun x => (x.1, x.2.1, some x.2.2) from h,
    List.getD_eq_getElem _ _ (by rw [List.length_map, oddPal_length]; exact hk), List.getElem_map]
  simp [oddPal]

/-- **The palette slots read as the replicated primitive states of their generators** at a point where `zetaN t`
is `ζ`. -/
theorem odd_pal_mat {Lz : List ℝ} (hp : palOK (oddPal cc) s.view = true) (hL : s.Lits Lz A)
    (hz : NumC.val (envOf Lz) (zetaN cc.1) = zetaTwo cc.1) {k : ℕ} (hk : k < (oddGens cc).length) :
    s.rows k = q ^ (oddGens cc)[k].len ∧ s.cols k = 1 ∧
      s.mat A k = flat (C := Col) (oddGens cc)[k].len 0
        (fun ys _ => ogState cc (repDeg cc) (oddGens cc)[k] ys) := by
  have hm := mats_oddPalette cc hp hk
  set g := (oddGens cc)[k] with hg
  have hr : s.rows k = (oddPalState cc g).1 := by unfold Shape.rows; rw [hm]
  have hc : s.cols k = (oddPalState cc g).2.1 := by unfold Shape.cols; rw [hm]
  have hq : q ^ g.len = (oddPalState cc g).1 := by
    simp only [oddPalState]
    rw [card_rep, ← pow_mul]
  have hlit : s.litOf k = some (oddPalState cc g).2.2 := by unfold Shape.litOf; rw [hm]
  have hc1 : (oddPalState cc g).2.1 = 1 := rfl
  refine ⟨hr.trans hq.symm, hc.trans hc1, ?_⟩
  refine Boxed.ext ((boxed_mat k).mono (hr.trans hq.symm) (hc.trans hc1))
    ((boxed_flat _ _ _).mono rfl (by simp)) fun i hi j hj => ?_
  have hi' : i < s.rows k := by rw [hr, ← hq]; exact hi
  have hj' : j < s.cols k := by rw [hc, hc1]; exact hj
  simp only [Shape.mat, fbox, hi', hj', and_self, ↓reduceIte]
  rw [(hL k _ hlit i hi' j hj').2]
  exact oddPalState_lit cc hz g i j (by rw [← hr]; exact hi') (by rw [← hc]; exact hj')

end Palette

/-! ### Sorts and their literal letters -/

section Codes

omit [NeZero cc.2.2.1]

/-- **The literal letters of the sorts** in a layout: a sort by its index `sortIdx`. -/
def oddIota : OddSort (2 ^ (cc.1 + 1)) ⊕ Empty → ℕ :=
  Sum.elim (fun x => sortIdx (2 ^ (cc.1 + 1)) (x.1, x.2.val)) fun e => e.elim

/-- The `k`-th odd generator is the generator of the `k`-th code. -/
theorem getElem_oddGens {k : ℕ} (hk : k < (oddGens cc).length) : (oddGens cc)[k] = OGen.ofCode (genAt cc k) := by
  have hk' : k < (oddGensC cc).length := by rw [← map_ofCode_oddGensC cc, List.length_map] at hk; exact hk
  rw [List.getElem_of_eq (map_ofCode_oddGensC cc).symm, List.getElem_map]
  simp only [genAt, List.getD_eq_getElem _ _ hk']

/-- There are at least `2 · 2^(t+1)` odd generators. -/
theorem two_mul_le_length : 2 * 2 ^ (cc.1 + 1) ≤ (oddGens cc).length := by
  rw [← map_ofCode_oddGensC, List.length_map]
  simp only [oddGensC, List.length_append, List.length_map, List.length_range]
  omega

/-- The cup of a sort is the generator at the index of the sort. -/
theorem genAt_cup (x : OddSort (2 ^ (cc.1 + 1))) :
    genAt cc (sortIdx (2 ^ (cc.1 + 1)) (x.1, x.2.val)) = (0, x.1, x.2.val, 0, []) := by
  obtain ⟨b, u⟩ := x
  have hu : u.val < 2 ^ (cc.1 + 1) := ZMod.val_lt u
  simp only [genAt, oddGensC, sortIdx, List.append_assoc]
  cases b
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, hu]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, List.getElem?_append_left, hu]

/-- The index of every odd sort is below `2 · 2^(t+1)`. -/
theorem sortIdx_lt (x : OddSort (2 ^ (cc.1 + 1))) : sortIdx (2 ^ (cc.1 + 1)) (x.1, x.2.val) < 2 * 2 ^ (cc.1 + 1) := by
  obtain ⟨b, u⟩ := x
  have hu : u.val < 2 ^ (cc.1 + 1) := ZMod.val_lt u
  cases b <;> simp [sortIdx] <;> omega

/-- Every sort of a generator has residue below `h`. -/
theorem sorts_lt (h : ℕ) (hh0 : 0 < h) (g : OGen) : ∀ p ∈ g.sorts h, p.2 < h := by
  cases g <;> simp [OGen.sorts, Nat.mod_lt _ hh0, hh0]

/-- **The literal word of a generator** is the list of the literal letters of the sorts of its word. -/
theorem genW_wT (e : OCode) :
    (wlistL (wT (sortO cc) ((OGen.ofCode e).zsorts (2 ^ (cc.1 + 1))))).map (oddIota cc) =
      genW (2 ^ (cc.1 + 1)) e := by
  rw [wlistL_wT', List.map_map, genW, OGen.zsorts, List.map_map]
  refine List.map_congr_left fun p hp => ?_
  simp only [Function.comp_apply, oddIota, sortO, Sum.elim_inl, ZMod.val_natCast]
  rw [Nat.mod_eq_of_lt (sorts_lt _ (by positivity) _ p hp)]

end Codes

/-! ### The checks at a passing certificate -/

section Checks

variable {s : Shape} {A : ℕ → FM} {lay : ColsLayout} {Lz : List ℝ}

/-- A passing odd column check passes the leaf, cup, sort and tested-word checks. -/
theorem oddColsCheck_spec (h : oddColsCheck cc s lay = true) :
    leafOKC s lay (oddLeafD cc) = true ∧ oddCupsOK cc lay = true ∧ oddSortsOK lay = true ∧
      oddTestedOK cc lay = true := by
  simp only [oddColsCheck, Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

omit [NeZero cc.2.2.1] in
/-- **The tested literal word is `V^{2h}`**, the encoding of `V_{L,0} V_{L,0}`. -/
theorem odd_hw₀C (h : oddTestedOK cc lay = true) :
    (List.replicate (2 * 2 ^ (cc.1 + 1)) (Sum.inl true : Bool ⊕ Empty)).map carIota = lay.2.2.1 := by
  simp only [oddTestedOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rw [List.map_replicate]
  exact (List.eq_replicate_iff.2 ⟨h.1, h.2⟩).symm

/-- The palette cup of a sort of the left shore of charge `u < h` is a listed cup reading as the coordinate cup. -/
theorem cup_of_listed (hp : palOK (oddPal cc) s.view = true) (hL : s.Lits Lz A)
    (hz : NumC.val (envOf Lz) (zetaN cc.1) = zetaTwo cc.1) {u : ℕ} (hu : u < 2 ^ (cc.1 + 1)) {a b : ℕ}
    (hl : cupListed lay.1.2.2.1 u a b = true) (y : Bool ⊕ Empty) (ha : a = carIota y)
    (hb : b = carIota ((carDu cc).dual y)) :
    ∃ cu ∈ lay.1.2.2.1, cu.2.1 = carIota y ∧ cu.2.2 = carIota ((carDu cc).dual y) ∧
      s.rows cu.1 = carNL cc y * carNL cc ((carDu cc).dual y) ∧ s.cols cu.1 = 1 ∧
      s.mat A cu.1 = toFM ((carDu cc).cup y) := by
  have hval : ((u : ZMod (2 ^ (cc.1 + 1))) : ZMod (2 ^ (cc.1 + 1))).val = u := ZMod.val_cast_of_lt hu
  have hk : u < (oddGens cc).length :=
    lt_of_lt_of_le (by omega : u < 2 * 2 ^ (cc.1 + 1)) (two_mul_le_length cc)
  simp only [cupListed, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hl
  obtain ⟨cu, hcu, ⟨h1, h2⟩, h3⟩ := hl
  obtain ⟨hr, hc, hm⟩ := odd_pal_mat cc hp hL hz hk
  have e : genAt cc u = (0, false, u, 0, []) := by
    have := genAt_cup cc (false, (u : ZMod (2 ^ (cc.1 + 1))))
    simpa [sortIdx, hval] using this
  have hg : (oddGens cc)[u] = .cup false u := by
    rw [getElem_oddGens cc hk, e]; rfl
  refine ⟨cu, hcu, h2.trans ha, h3.trans hb, ?_, ?_, ?_⟩
  · rw [h1, hr, hg]; simp [OGen.len, sq]
  · rw [h1, hc]
  · rw [h1, hm, hg]
    show flat (C := Fin (repDeg cc) → Fin cc.2.2.1) 2 0
        (fun ys _ => ogState cc (repDeg cc) (.cup false u) ys) =
      toFM (ofFMOn _ : 𝟙_ (Obj (fullOn _ (carNL cc))) ⟶ _)
    rw [toFM_ofFMOn, osize_tensor, osize_unit]
    have hs : ∀ z, osize (letterOn (Bool ⊕ Empty) (carNL cc) z) = q := fun _ => rfl
    rw [hs, hs]
    rw [fbox_of_boxed ((boxed_flat 2 0 _).mono (sq _) (pow_zero _))]
    refine flat_congr fun y z hy _ => ?_
    match y, hy with
    | [a, b], _ => rw [ogState_cup]; simp [cupL, pairD]

/-- **The carrier cups are listed cups reading as the coordinate cups**: the palette cups of `V_{L,1}` on `V V^∨`
and of `V_{L,-1}` on `V^∨ V`. -/
theorem odd_hcupC (hp : palOK (oddPal cc) s.view = true) (hL : s.Lits Lz A)
    (hz : NumC.val (envOf Lz) (zetaN cc.1) = zetaTwo cc.1) (h : oddCupsOK cc lay = true) :
    ∀ y, ∃ cu ∈ lay.1.2.2.1, cu.2.1 = carIota y ∧ cu.2.2 = carIota ((carDu cc).dual y) ∧
      s.rows cu.1 = carNL cc y * carNL cc ((carDu cc).dual y) ∧ s.cols cu.1 = 1 ∧
      s.mat A cu.1 = toFM ((carDu cc).cup y) := by
  simp only [oddCupsOK, Bool.and_eq_true] at h
  have h2 : 2 ≤ 2 ^ (cc.1 + 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (cc.1 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rintro ((_ | _) | e)
  · exact cup_of_listed cc hp hL hz (by omega) h.2 _ rfl rfl
  · exact cup_of_listed cc hp hL hz (by omega) h.1 _ rfl rfl
  · exact e.elim

/-- The images of the listed cups (`gensOKC`). -/
theorem cupImg_of_gens (h : gensOKC s lay = true) :
    ∀ cu ∈ lay.1.2.2.1, ∃ g ∈ lay.2.2.2.1, g.2.1 = cu.1 ∧ g.2.2.1 = [] ∧ g.2.2.2 = [cu.2.1, cu.2.2] := by
  simp only [gensOKC, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  intro cu hcu
  obtain ⟨g, hg, ⟨h1, h2⟩, h3⟩ := h.2 cu hcu
  exact ⟨g, hg, h1, h2, h3⟩

/-- **The carrier caps are physical literals**: the adjoints of the images of the cups of the dual carriers. -/
theorem odd_hcapC (hp : palOK (oddPal cc) s.view = true) (hL : s.Lits Lz A)
    (hz : NumC.val (envOf Lz) (zetaN cc.1) = zetaTwo cc.1) (hgens : gensOKC s lay = true)
    (h : oddCupsOK cc lay = true) :
    ∀ y, LPh (carNL cc) (PhysBaseW s A lay (carNL cc) carIota)
      (U := .tensor (.letter ((carDu cc).dual y)) (.letter y)) (V := .empty) ((carDu cc).cap y) := by
  intro y
  obtain ⟨cu, hcu, h1, h2, -, -, hm⟩ := odd_hcupC cc hp hL hz h ((carDu cc).dual y)
  obtain ⟨g, hg, hg1, hg2, hg3⟩ := cupImg_of_gens hgens cu hcu
  have hdd : (carDu cc).dual ((carDu cc).dual y) = y := by
    rcases y with b | e
    · simp [carDu]
    · exact e.elim
  refine LitGen.base ⟨g, hg, Or.inr ⟨by simp [wlistL, hg2], ?_, ?_⟩⟩
  · rw [hg3, h1, h2, hdd]
    rfl
  · show toFM (ofFMOn _ : real (letterOn (Bool ⊕ Empty) (carNL cc))
        (.tensor (.letter ((carDu cc).dual y)) (.letter y)) ⟶ real (letterOn (Bool ⊕ Empty) (carNL cc)) .empty) = _
    rw [toFM_ofFMOn, osize_real, osize_real, hg1, hm]
    show _ = fadj _ _ (fbox _ _ (toFM (ofFMOn _ : 𝟙_ (Obj (fullOn _ (carNL cc))) ⟶ _)))
    rw [toFM_ofFMOn, osize_tensor, osize_unit]
    have hs : ∀ z, osize (letterOn (Bool ⊕ Empty) (carNL cc) z) = q := fun _ => rfl
    rw [hs, hs]
    simp only [SymPlGH.Decision.Diagram.wsize]
    rw [fbox_of_boxed ((boxed_flat 2 0 _).mono (sq _) (pow_zero _)),
      fbox_of_boxed ((boxed_flat 2 0 _).mono (sq _) (pow_zero _)),
      fbox_of_boxed ((boxed_fadj _ _ _).mono (pow_zero _) (sq _)), sq, pow_zero]

end Checks

end SymPlGH.Decision.Compile.Bal.OddPal
