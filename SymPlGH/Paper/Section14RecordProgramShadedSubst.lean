module

public import SymPlGH.Paper.Section14RecordProgramShadedPathKeys

/-!
# A tree in place of a corner leaf by a machine (proof of Lemma 14.23)

The tokens of a tree with a tree `s` in place of its corner leaves `k` (`RTree.sbSubstCorner`) are the tokens of the
tree with a hole at each such leaf, each hole filled by the tokens of `s`. The tokens with holes are a fold of the
tree (`scTree`) that does not read `s`: an equality tensor writes its two tokens before those of its further legs, a
crossing its four tokens before those of its child, a leaf its tokens or a hole. The fold keeps its bounds
(`scGood`), so its machine computes it on every input, and `substCornerP` puts a tree in place of a corner leaf of
every tree (`substCornerP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run flattenProgram flattenProgram_run eqP eqP_run mapWithProgram
  mapWithProgram_run entProgram entProgram_run inProgram inProgram_run flatMapWithProgram flatMapWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run)

/-- A token with holes: a hole, or a token. -/
abbrev ScV := List (Bool × ℕ)

/-- Tokens without holes. -/
def scToks (l : List ℕ) : ScV := l.map fun x => (false, x)

mutual
/-- **The tokens of a tree with a hole at each corner leaf `k`.** -/
def scTree (k : ℕ) : RTree → ScV
  | .equality cs => scToks [0, (scForest k cs).length] ++ (scForest k cs).flatten
  | .crossing key p inv c => scToks [1, key, p, inv.toNat] ++ scTree k c
  | .readout key m p d => scToks [2, key, m, p, d]
  | .corner c => if c = k then [(true, 0)] else scToks [3, c]

/-- The tokens with holes of the further legs. -/
def scForest (k : ℕ) : RForest → List ScV
  | .nil => []
  | .cons t rest => scTree k t :: scForest k rest
end

/-- The holes filled by the tokens `w`. -/
def scFill (w : List ℕ) (v : ScV) : List ℕ := v.flatMap fun x => if x.1 then w else [x.2]

theorem scFill_append (w : List ℕ) (a b : ScV) : scFill w (a ++ b) = scFill w a ++ scFill w b := by
  simp [scFill]

theorem scFill_toks (w l : List ℕ) : scFill w (scToks l) = l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [scToks, scFill] at ih ⊢; simp [ih]

mutual
/-- **The holes filled by the tokens of `s` give the tokens of the tree with `s` in place of the leaves `k`.** -/
theorem scFill_tree (k : ℕ) (s : RTree) : ∀ t : RTree, scFill s.code (scTree k t) = (RTree.sbSubstCorner k s t).code
  | .equality cs => by
      rw [scTree, scFill_append, scFill_toks, (scFill_forest k s cs).1, (scFill_forest k s cs).2]
      simp [RTree.sbSubstCorner, RTree.code]
  | .crossing key p inv c => by
      rw [scTree, scFill_append, scFill_toks, scFill_tree k s c]
      simp [RTree.sbSubstCorner, RTree.code]
  | .readout key m p d => by
      rw [scTree, scFill_toks]; simp [RTree.sbSubstCorner, RTree.code]
  | .corner c => by
      by_cases h : c = k
      · simp [scTree, h, scFill, RTree.sbSubstCorner]
      · simp only [scTree, h, if_false, scFill_toks, RTree.sbSubstCorner, RTree.code]

theorem scFill_forest (k : ℕ) (s : RTree) : ∀ cs : RForest,
    (scForest k cs).length = (cs.sbSubstCorner k s).length ∧
      scFill s.code (scForest k cs).flatten = (cs.sbSubstCorner k s).code
  | .nil => ⟨rfl, rfl⟩
  | .cons t rest => by
      obtain ⟨h1, h2⟩ := scFill_forest k s rest
      refine ⟨by simp [scForest, RForest.sbSubstCorner, RForest.length, h1], ?_⟩
      rw [scForest, List.flatten_cons, scFill_append, scFill_tree k s t, h2]
      rfl
end

/-! ## The machines of the rules -/

/-- The encoding of a token with holes. -/
abbrev scEBits : BitEncoding (Bool × ℕ) := prodBitEncoding BB NB

/-- The encoding of tokens with holes. -/
abbrev scVBits : BitEncoding ScV := listBitEncoding scEBits

/-- Tokens without holes from programs of numbers. -/
def scToksP {I : Type} {eI : BitEncoding I} (xs : List (Program I ℕ eI NB)) : Program I ScV eI scVBits :=
  mapWithProgram (numsP xs) ((constant _ BB false).fanout (entProgram NB))

@[simp] theorem scToksP_run {I : Type} {eI : BitEncoding I} (xs : List (Program I ℕ eI NB)) (i : I) :
    (scToksP xs).run i = scToks (xs.map fun x => x.run i) := by
  simp [scToksP, scToks]

/-- The machine of the rule at an equality tensor. -/
def scEqP : Program (List ScV × ℕ) (ScV × ℕ) (prodBitEncoding (listBitEncoding scVBits) NB)
    (prodBitEncoding scVBits NB) :=
  let vs : Program _ (List ScV) (prodBitEncoding (listBitEncoding scVBits) NB) (listBitEncoding scVBits) :=
    projectFirst _ NB
  (appP (scToksP [natProgram 0, lengthProgram vs]) (flattenProgram vs)).fanout (projectSecond _ NB)

/-- The machine of the rule at a crossing. -/
def scCrossP : Program ((ℕ × ℕ × Bool) × ScV × ℕ) (ScV × ℕ)
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB BB)) (prodBitEncoding scVBits NB))
    (prodBitEncoding scVBits NB) :=
  let e := prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB BB)) (prodBitEncoding scVBits NB)
  let key : Program _ ℕ e NB := (projectFirst NB _).comp (projectFirst _ _)
  let p : Program _ ℕ e NB := (projectFirst NB BB).comp ((projectSecond NB _).comp (projectFirst _ _))
  let inv : Program _ Bool e BB := (projectSecond NB BB).comp ((projectSecond NB _).comp (projectFirst _ _))
  let v : Program _ ScV e scVBits := (projectFirst scVBits NB).comp (projectSecond _ _)
  (appP (scToksP [natProgram 1, key, p, boolNatP inv]) v).fanout ((projectSecond scVBits NB).comp (projectSecond _ _))

/-- The machine of the rule at a readout leaf. -/
def scReadoutP : Program ((ℕ × ℕ × ℕ × ℕ) × ℕ) (ScV × ℕ)
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB NB))) NB)
    (prodBitEncoding scVBits NB) :=
  let e := prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB NB))) NB
  let f := projectFirst (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB NB))) NB
  let x1 : Program _ ℕ e NB := (projectFirst NB _).comp f
  let x2 : Program _ ℕ e NB := (projectFirst NB _).comp ((projectSecond NB _).comp f)
  let x3 : Program _ ℕ e NB := (projectFirst NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp f))
  let x4 : Program _ ℕ e NB := (projectSecond NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp f))
  (scToksP [natProgram 2, x1, x2, x3, x4]).fanout (projectSecond _ NB)

/-- The machine of the rule at a corner leaf. -/
def scCornerP : Program (ℕ × ℕ) (ScV × ℕ) (prodBitEncoding NB NB) (prodBitEncoding scVBits NB) :=
  let c : Program (ℕ × ℕ) ℕ (prodBitEncoding NB NB) NB := projectFirst NB NB
  let k : Program (ℕ × ℕ) ℕ (prodBitEncoding NB NB) NB := projectSecond NB NB
  (ifProgram (eqP c k) (constant _ scVBits [(true, 0)]) (scToksP [natProgram 3, c])).fanout k

/-- **The fold of the tokens with holes**, with its machines; the name of the leaf is the threaded state. -/
def scAlg : FoldAlg ScV ℕ scVBits NB where
  v₀ := scToks [3, 0]
  eqP := scEqP
  crossProgram := scCrossP
  readoutP := scReadoutP
  cornerP := scCornerP

theorem scEqP_run (vs : List ScV) (k : ℕ) :
    scEqP.run (vs, k) = (scToks [0, vs.length] ++ vs.flatten, k) := by
  simp [scEqP]

theorem scCrossP_run (f : ℕ × ℕ × Bool) (v : ScV) (k : ℕ) :
    scCrossP.run (f, v, k) = (scToks [1, f.1, f.2.1, f.2.2.toNat] ++ v, k) := by
  simp [scCrossP]

theorem scReadoutP_run (f : ℕ × ℕ × ℕ × ℕ) (k : ℕ) :
    scReadoutP.run (f, k) = (scToks [2, f.1, f.2.1, f.2.2.1, f.2.2.2], k) := by
  simp [scReadoutP]

theorem scCornerP_run (c k : ℕ) :
    scCornerP.run (c, k) = (if c = k then [(true, 0)] else scToks [3, c], k) := by
  by_cases h : c = k <;> simp [scCornerP, h]

mutual
theorem scAlg_tree (k : ℕ) : ∀ t : RTree, scAlg.tree t k = (scTree k t, k)
  | .equality cs => by
      rw [FoldAlg.tree, scAlg_forest k cs]
      show scEqP.run _ = _
      rw [scEqP_run]; rfl
  | .crossing key p inv c => by
      rw [FoldAlg.tree, scAlg_tree k c]
      show scCrossP.run _ = _
      rw [scCrossP_run]; rfl
  | .readout key m p d => by
      show scReadoutP.run _ = _
      rw [scReadoutP_run]; rfl
  | .corner c => by
      show scCornerP.run _ = _
      rw [scCornerP_run]; rfl

theorem scAlg_forest (k : ℕ) : ∀ cs : RForest, scAlg.forest cs k = (scForest k cs, k)
  | .nil => rfl
  | .cons t rest => by
      simp only [FoldAlg.forest, scAlg_tree k t, scAlg_forest k rest, scForest]
end

/-! ## The bounds -/

/-- The bound of a value: nonempty, its numbers at most `M` plus its length. -/
def ScQV (M : ℕ) (v : ScV) : Prop := 1 ≤ v.length ∧ ∀ x ∈ v, x.2 ≤ M + 3 + v.length

theorem sc_sum_length_ge (vs : List ScV) (h : ∀ v ∈ vs, 1 ≤ v.length) : vs.length ≤ vs.flatten.length := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
      have := h v (List.mem_cons_self ..)
      have := ih fun w hw => h w (List.mem_cons_of_mem _ hw)
      simp only [List.flatten_cons, List.length_append, List.length_cons]; omega

theorem sc_le_flatten_length {vs : List ScV} {v : ScV} (hv : v ∈ vs) : v.length ≤ vs.flatten.length := by
  rw [List.length_flatten]
  exact List.le_sum_of_mem (List.mem_map_of_mem hv)

theorem mem_scToks {l : List ℕ} {x : Bool × ℕ} (h : x ∈ scToks l) : x.2 ∈ l := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
  exact hy

/-- **The fold of the tokens with holes keeps its bounds.** -/
theorem scGood (M k : ℕ) :
    scAlg.FoldGood M (fun _ => ScQV M) (fun _ s => s = k) List.length 5 where
  monoV := fun _ _ h => h
  monoS := fun _ _ h => h
  v₀ := fun _ => ⟨by simp [scAlg, scToks], fun x hx => by
    have h := mem_scToks (show x ∈ scToks [3, 0] from hx)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    show x.2 ≤ M + 3 + 2
    omega⟩
  eq := by
    intro n vs s hv hs
    subst hs
    refine ⟨?_, by show (scEqP.run _).2 = _; rw [scEqP_run]⟩
    show ScQV M (scEqP.run (vs, s)).1
    rw [scEqP_run]
    have hge := sc_sum_length_ge vs fun v hv' => (hv v hv').1
    refine ⟨by simp [scToks], fun x hx => ?_⟩
    simp only [List.length_append, scToks, List.length_map, List.length_cons, List.length_nil] at hx ⊢
    rcases List.mem_append.1 hx with hx | hx
    · have := mem_scToks hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      omega
    · obtain ⟨v, hv', hxv⟩ := List.mem_flatten.1 hx
      have := (hv v hv').2 x hxv
      have := sc_le_flatten_length hv'
      omega
  cross := by
    intro n f v s hf1 hf2 hv hs
    subst hs
    refine ⟨?_, by show (scCrossP.run _).2 = _; rw [scCrossP_run]⟩
    show ScQV M (scCrossP.run (f, v, s)).1
    rw [scCrossP_run]
    obtain ⟨q1, q2⟩ := hv
    refine ⟨by simp [scToks], fun x hx => ?_⟩
    simp only [List.length_append, scToks, List.length_map, List.length_cons, List.length_nil] at hx ⊢
    rcases List.mem_append.1 hx with hx | hx
    · have := mem_scToks hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      have : f.2.2.toNat ≤ 1 := Bool.toNat_le _
      omega
    · have := q2 x hx; omega
  readout := by
    intro n f s h1 h2 h3 h4 hs
    subst hs
    refine ⟨⟨?_, fun x hx => ?_⟩, by show (scReadoutP.run _).2 = _; rw [scReadoutP_run]⟩
    · show 1 ≤ (scReadoutP.run (f, s)).1.length
      rw [scReadoutP_run]; simp [scToks]
    · change x ∈ (scReadoutP.run (f, s)).1 at hx
      show x.2 ≤ M + 3 + (scReadoutP.run (f, s)).1.length
      rw [scReadoutP_run] at hx ⊢
      have := mem_scToks hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      dsimp only
      simp only [scToks, List.length_map, List.length_cons, List.length_nil]
      omega
  corner := by
    intro n c s h1 hs
    subst hs
    refine ⟨⟨?_, fun x hx => ?_⟩, by show (scCornerP.run _).2 = _; rw [scCornerP_run]⟩
    · show 1 ≤ (scCornerP.run (c, s)).1.length
      rw [scCornerP_run]; split_ifs <;> simp [scToks]
    · change x ∈ (scCornerP.run (c, s)).1 at hx
      show x.2 ≤ M + 3 + (scCornerP.run (c, s)).1.length
      rw [scCornerP_run] at hx ⊢
      split_ifs at hx ⊢
      · simp at hx; subst hx; simp
      · have := mem_scToks hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        dsimp only
        simp only [scToks, List.length_map, List.length_cons, List.length_nil]
        omega
  μv₀ := by simp [scAlg, scToks]
  μeq := by
    intro n vs s _ _
    show (scEqP.run (vs, s)).1.length ≤ _
    rw [scEqP_run]; simp [scToks, List.length_flatten]
  μcross := by
    intro n f v s _ _
    show (scCrossP.run (f, v, s)).1.length ≤ _
    rw [scCrossP_run]; simp [scToks]
  μreadout := by
    intro f s
    show (scReadoutP.run (f, s)).1.length ≤ _
    rw [scReadoutP_run]; simp [scToks]
  μcorner := by
    intro x s
    show (scCornerP.run (x, s)).1.length ≤ _
    rw [scCornerP_run]; split_ifs <;> simp [scToks]

/-- The bound of the bits of a value or state of the fold of the tokens with holes. -/
def scB (Y : ℕ) : ℕ := 2 * (Y * (Y + 4) + 1) + Y

theorem sc_budget_poly (Y : ℕ) (hY : 1 ≤ Y) :
    2 * (2 * (Y * (Y + 1) + 1)) + 1 +
      (2 * (2 * (Y * (16 * (Y + 1) + 2 * (Y * (scB Y + 1) + 1) + 8 + 1) + 1)) + 1 +
        (2 * (scB Y + 1) + 1 + scB Y)) ≤ 10 ^ 6 * Y ^ 4 := by
  have h1 : 1 ≤ Y ^ 4 := Nat.one_le_pow _ _ hY
  have h2 : Y ≤ Y ^ 4 := by simpa using Nat.pow_le_pow_right hY (show 1 ≤ 4 by omega)
  have h3 : Y ^ 2 ≤ Y ^ 4 := Nat.pow_le_pow_right hY (by omega)
  have h4 : Y ^ 3 ≤ Y ^ 4 := Nat.pow_le_pow_right hY (by omega)
  unfold scB
  ring_nf
  omega

/-- **The machine of the tokens with holes.** -/
def scTreeP : Program (RTree × ℕ) (ScV × ℕ) (FoldAlg.foldTreeInBits NB) (prodBitEncoding scVBits NB) :=
  scAlg.treeP 0 (10 ^ 14) 4

theorem scTreeP_run (t : RTree) (k : ℕ) : scTreeP.run (t, k) = (scTree k t, k) := by
  set sz := (FoldAlg.foldTreeInBits NB).size (t, k) with hsz
  set M := t.code.foldr max 0 + 1 with hM
  set Y := 100 * (sz + 1) with hY
  have hsz' : sz = 2 * LNB.size t.code + 1 + NB.size k := by
    simp only [hsz, FoldAlg.foldTreeInBits, prodBitEncoding_size]; rfl
  have hL : t.code.length ≤ LNB.size t.code := length_le_listBitEncodingSize natBitEncoding t.code
  have hm : Nat.size (t.code.foldr max 0) ≤ sz := by
    rcases foldr_max_mem t.code with h | h
    · rw [h]; simp
    · have := elementSize_le_listBitEncodingSize natBitEncoding h
      rw [natBitEncoding_size_eq_natSize] at this
      change Nat.size _ ≤ LNB.size t.code at this
      omega
  have hMs : Nat.size M ≤ sz + 1 := by
    show Nat.size (t.code.foldr max 0 + 1) ≤ sz + 1
    have := natSize_add_le (t.code.foldr max 0) 1
    have : Nat.size 1 = 1 := by decide
    omega
  have hbits : ∀ y ≤ M + (3 + 30 * t.code.length), Nat.size y ≤ Y := by
    intro y hy
    have a1 := natSize_add_le M (3 + 30 * t.code.length)
    have a3 := natSize_le_self_nat (3 + 30 * t.code.length)
    have := Nat.size_le_size hy
    have : max (Nat.size M) (Nat.size (3 + 30 * t.code.length)) ≤ 31 * sz + 3 := max_le (by omega) (by omega)
    omega
  have hrun := scAlg.treeP_run 0 (10 ^ 14) 4 t k M (scB Y) (scGood M k) rfl (by omega)
    (fun y hy => (le_foldr_max_nat hy).trans (by omega))
    (fun n hn v hv hμ => by
      obtain ⟨q1, q2⟩ := hv
      have hlen : v.length ≤ Y := by omega
      have hel : ∀ x ∈ v, scEBits.size x ≤ Y + 3 := by
        intro x hx
        have := hbits x.2 ((q2 x hx).trans (by omega))
        simp only [scEBits, prodBitEncoding_size, boolBitEncoding_size, natBitEncoding_size_eq_natSize]
        omega
      have hz := listBitEncoding_size_le scEBits v (Y + 3) hel
      have : v.length * (Y + 3 + 1) ≤ Y * (Y + 4) := Nat.mul_le_mul_right _ hlen |>.trans (by ring_nf; omega)
      show (listBitEncoding scEBits).size v ≤ scB Y
      unfold scB
      omega)
    (fun n hn s' hs' => by
      rw [hs']
      show NB.size k ≤ scB Y
      unfold scB; omega)
    (by
      have hb4 := sc_budget_poly Y (by omega)
      have hst : FoldAlg.foldStateBound M t.code.length (scB Y) ≤
          2 * (2 * (Y * (Y + 1) + 1)) + 1 +
            (2 * (2 * (Y * (16 * (Y + 1) + 2 * (Y * (scB Y + 1) + 1) + 8 + 1) + 1)) + 1 +
              (2 * (scB Y + 1) + 1 + scB Y)) := by
        unfold FoldAlg.foldStateBound
        have hl : t.code.length ≤ Y := by omega
        have hs : Nat.size M ≤ Y := by omega
        gcongr
      have e : 10 ^ 6 * Y ^ 4 = 10 ^ 14 * (sz + 1) ^ 4 := by rw [hY]; ring
      rw [← hsz]
      omega)
  rw [scTreeP, hrun, scAlg_tree]

/-- **The machine of a tree in place of a corner leaf**: the tree `t` with `s` in place of its corner leaves `k`. -/
def substCornerP : Program ((RTree × ℕ) × RTree) RTree (prodBitEncoding (FoldAlg.foldTreeInBits NB) rtreeBits)
    rtreeBits :=
  let e := prodBitEncoding (FoldAlg.foldTreeInBits NB) rtreeBits
  let v : Program _ ScV e scVBits := (projectFirst scVBits NB).comp (scTreeP.comp (projectFirst _ rtreeBits))
  rtreeP (flatMapWithProgram v (ifProgram ((projectFirst BB NB).comp (entProgram scEBits))
      (inProgram (rtreeCodeP (projectSecond _ rtreeBits))) (singleProgram ((projectSecond BB NB).comp (entProgram scEBits)))))
    (fun j => RTree.sbSubstCorner j.1.2 j.2 j.1.1) fun j => by
      obtain ⟨⟨t, k⟩, s⟩ := j
      simp only [flatMapWithProgram_run, ifProgram_run, Program.comp_run, Function.comp_apply, entProgram_run, inProgram_run,
        rtreeCodeP_run, projectFirst_run, projectSecond_run, singleProgram_run]
      show List.flatMap _ (((projectFirst scVBits NB).comp (scTreeP.comp
        (projectFirst (FoldAlg.foldTreeInBits NB) rtreeBits))).run ((t, k), s)) = _
      simp only [Program.comp_run, Function.comp_apply, projectFirst_run, scTreeP_run]
      rw [← scFill_tree k s t]
      rfl

theorem substCornerP_run (t : RTree) (k : ℕ) (s : RTree) : substCornerP.run ((t, k), s) = RTree.sbSubstCorner k s t := rfl

end SymPlGH.Paper.Section14Record
