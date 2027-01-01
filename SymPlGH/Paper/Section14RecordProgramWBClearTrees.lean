module

public import SymPlGH.Paper.Section14RecordProgramShadedSubst
public import SymPlGH.Paper.Section14RecordProgramVacCross
public import SymPlGH.Paper.Section14RecordMoveWBClearPass
public import SymPlGH.Paper.Section14RecordMoveWBClearFlip

/-!
# The crossings of a tree re-read by a machine (proof of Theorem 14.10, `Clearing`)

The pass of a deleted corner extends the node of the crossing above the corner (`RTree.setNode`), and the passage on
the stem reads a crossing on a new node by the passage (`RTree.flipKey`). Both rewrite only the four tokens of the
crossings with one key: the tokens of the rewritten tree are a fold of the tree (`hdAlg`) with the key, the new node
and whether the passage is reset as the threaded state. The fold keeps its bounds (`hdGood`), so `setNodeP` and
`flipKeyP` compute both rewrites on every tree (`setNodeP_run`, `flipKeyP_run`). The tree with a new crossing above a
corner leaf is the tree with a tree in place of that leaf (`substCorner_eq_sb`), and the crossing directly above a
corner leaf is the one `RTree.crossAt` finds (`cornerCrossing_eq_crossAt`).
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

/-! ## The rewritten trees -/

/-- The state of the rewrite: the key, the new node, and whether the passage is reset. -/
abbrev HdS := ℕ × ℕ × Bool

/-- The encoding of the state of the rewrite. -/
abbrev hdSBits : BitEncoding HdS := prodBitEncoding NB (prodBitEncoding NB BB)

/-- The four tokens of a crossing after the rewrite. -/
def hdCross (s : HdS) (f : ℕ × ℕ × Bool) : List ℕ :=
  [1, f.1, if f.1 = s.1 then s.2.1 else f.2.1, (if f.1 = s.1 then (if s.2.2 then false else f.2.2) else f.2.2).toNat]

mutual
/-- **The tokens of a tree with the crossings of one key rewritten.** -/
def hdTree (s : HdS) : RTree → List ℕ
  | .equality cs => [0, (hdForest s cs).length] ++ (hdForest s cs).flatten
  | .crossing key p inv c => hdCross s (key, p, inv) ++ hdTree s c
  | .readout key m p d => [2, key, m, p, d]
  | .corner c => [3, c]

/-- The tokens of the further legs. -/
def hdForest (s : HdS) : RForest → List (List ℕ)
  | .nil => []
  | .cons t rest => hdTree s t :: hdForest s rest
end

mutual
theorem hdTree_setNode (κ p' : ℕ) : ∀ t : RTree, hdTree (κ, p', false) t = (t.setNode κ p').code
  | .equality cs => by
      rw [hdTree, (hdForest_setNode κ p' cs).1, (hdForest_setNode κ p' cs).2]
      simp [RTree.setNode, RTree.code]
  | .crossing key p inv c => by
      rw [hdTree, hdTree_setNode κ p' c]
      by_cases h : key = κ <;> simp [hdCross, RTree.setNode, RTree.code, h]
  | .readout key m p d => by simp [hdTree, RTree.setNode, RTree.code]
  | .corner c => by simp [hdTree, RTree.setNode, RTree.code]

theorem hdForest_setNode (κ p' : ℕ) : ∀ cs : RForest,
    (hdForest (κ, p', false) cs).length = (cs.setNode κ p').length ∧
      (hdForest (κ, p', false) cs).flatten = (cs.setNode κ p').code
  | .nil => ⟨rfl, rfl⟩
  | .cons t rest => by
      obtain ⟨h1, h2⟩ := hdForest_setNode κ p' rest
      refine ⟨by simp [hdForest, RForest.setNode, RForest.length, h1], ?_⟩
      rw [hdForest, List.flatten_cons, hdTree_setNode κ p' t, h2]
      rfl
end

mutual
theorem hdTree_flipKey (κ p' : ℕ) : ∀ t : RTree, hdTree (κ, p', true) t = (t.flipKey κ p').code
  | .equality cs => by
      rw [hdTree, (hdForest_flipKey κ p' cs).1, (hdForest_flipKey κ p' cs).2]
      simp [RTree.flipKey, RTree.code]
  | .crossing key p inv c => by
      rw [hdTree, hdTree_flipKey κ p' c]
      by_cases h : key = κ <;> simp [hdCross, RTree.flipKey, RTree.code, h]
  | .readout key m p d => by simp [hdTree, RTree.flipKey, RTree.code]
  | .corner c => by simp [hdTree, RTree.flipKey, RTree.code]

theorem hdForest_flipKey (κ p' : ℕ) : ∀ cs : RForest,
    (hdForest (κ, p', true) cs).length = (cs.flipKey κ p').length ∧
      (hdForest (κ, p', true) cs).flatten = (cs.flipKey κ p').code
  | .nil => ⟨rfl, rfl⟩
  | .cons t rest => by
      obtain ⟨h1, h2⟩ := hdForest_flipKey κ p' rest
      refine ⟨by simp [hdForest, RForest.flipKey, RForest.length, h1], ?_⟩
      rw [hdForest, List.flatten_cons, hdTree_flipKey κ p' t, h2]
      rfl
end

/-! ## The machines of the rules -/

/-- The machine of the rule at an equality tensor. -/
def hdEqP : Program (List (List ℕ) × HdS) (List ℕ × HdS) (prodBitEncoding (listBitEncoding LNB) hdSBits)
    (prodBitEncoding LNB hdSBits) :=
  let vs : Program _ (List (List ℕ)) (prodBitEncoding (listBitEncoding LNB) hdSBits) (listBitEncoding LNB) :=
    projectFirst _ hdSBits
  (appP (numsP [natProgram 0, lengthProgram vs]) (flattenProgram vs)).fanout (projectSecond _ hdSBits)

/-- The machine of the rule at a crossing. -/
def hdCrossP : Program ((ℕ × ℕ × Bool) × List ℕ × HdS) (List ℕ × HdS)
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB BB)) (prodBitEncoding LNB hdSBits))
    (prodBitEncoding LNB hdSBits) :=
  let e := prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB BB)) (prodBitEncoding LNB hdSBits)
  let key : Program _ ℕ e NB := (projectFirst NB _).comp (projectFirst _ _)
  let p : Program _ ℕ e NB := (projectFirst NB BB).comp ((projectSecond NB _).comp (projectFirst _ _))
  let inv : Program _ Bool e BB := (projectSecond NB BB).comp ((projectSecond NB _).comp (projectFirst _ _))
  let v : Program _ (List ℕ) e LNB := (projectFirst LNB hdSBits).comp (projectSecond _ _)
  let st : Program _ HdS e hdSBits := (projectSecond LNB hdSBits).comp (projectSecond _ _)
  let κ : Program _ ℕ e NB := (projectFirst NB _).comp st
  let p' : Program _ ℕ e NB := (projectFirst NB BB).comp ((projectSecond NB _).comp st)
  let fl : Program _ Bool e BB := (projectSecond NB BB).comp ((projectSecond NB _).comp st)
  (appP (numsP [natProgram 1, key, ifProgram (eqP key κ) p' p,
      boolNatP (ifProgram (eqP key κ) (ifProgram fl (constant _ BB false) inv) inv)]) v).fanout st

/-- The machine of the rule at a readout leaf. -/
def hdReadoutP : Program ((ℕ × ℕ × ℕ × ℕ) × HdS) (List ℕ × HdS)
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB NB))) hdSBits)
    (prodBitEncoding LNB hdSBits) :=
  let e := prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB NB))) hdSBits
  let f := projectFirst (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB NB))) hdSBits
  let x1 : Program _ ℕ e NB := (projectFirst NB _).comp f
  let x2 : Program _ ℕ e NB := (projectFirst NB _).comp ((projectSecond NB _).comp f)
  let x3 : Program _ ℕ e NB := (projectFirst NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp f))
  let x4 : Program _ ℕ e NB := (projectSecond NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp f))
  (numsP [natProgram 2, x1, x2, x3, x4]).fanout (projectSecond _ hdSBits)

/-- The machine of the rule at a corner leaf. -/
def hdCornerP : Program (ℕ × HdS) (List ℕ × HdS) (prodBitEncoding NB hdSBits) (prodBitEncoding LNB hdSBits) :=
  (numsP [natProgram 3, projectFirst NB hdSBits]).fanout (projectSecond NB hdSBits)

/-- **The fold of the rewritten tokens**, with its machines; the key, the new node and the reset are the state. -/
def hdAlg : FoldAlg (List ℕ) HdS LNB hdSBits where
  v₀ := [3, 0]
  eqP := hdEqP
  crossProgram := hdCrossP
  readoutP := hdReadoutP
  cornerP := hdCornerP

theorem hdEqP_run (vs : List (List ℕ)) (s : HdS) : hdEqP.run (vs, s) = ([0, vs.length] ++ vs.flatten, s) := by
  simp [hdEqP]

theorem hdCrossP_run (f : ℕ × ℕ × Bool) (v : List ℕ) (s : HdS) :
    hdCrossP.run (f, v, s) = (hdCross s f ++ v, s) := by
  obtain ⟨key, p, inv⟩ := f
  obtain ⟨κ, p', fl⟩ := s
  by_cases h : key = κ <;> cases fl <;> simp [hdCrossP, hdCross, h]

theorem hdReadoutP_run (f : ℕ × ℕ × ℕ × ℕ) (s : HdS) :
    hdReadoutP.run (f, s) = ([2, f.1, f.2.1, f.2.2.1, f.2.2.2], s) := by
  simp [hdReadoutP]

theorem hdCornerP_run (c : ℕ) (s : HdS) : hdCornerP.run (c, s) = ([3, c], s) := by
  simp [hdCornerP]

mutual
theorem hdAlg_tree (s : HdS) : ∀ t : RTree, hdAlg.tree t s = (hdTree s t, s)
  | .equality cs => by
      rw [FoldAlg.tree, hdAlg_forest s cs]
      show hdEqP.run _ = _
      rw [hdEqP_run]; rfl
  | .crossing key p inv c => by
      rw [FoldAlg.tree, hdAlg_tree s c]
      show hdCrossP.run _ = _
      rw [hdCrossP_run]; rfl
  | .readout key m p d => by
      show hdReadoutP.run _ = _
      rw [hdReadoutP_run]; rfl
  | .corner c => by
      show hdCornerP.run _ = _
      rw [hdCornerP_run]; rfl

theorem hdAlg_forest (s : HdS) : ∀ cs : RForest, hdAlg.forest cs s = (hdForest s cs, s)
  | .nil => rfl
  | .cons t rest => by
      simp only [FoldAlg.forest, hdAlg_tree s t, hdAlg_forest s rest, hdForest]
end

/-! ## The bounds -/

/-- The bound of a value: nonempty, its numbers at most `P` plus its length. -/
def HdQV (P : ℕ) (v : List ℕ) : Prop := 1 ≤ v.length ∧ ∀ x ∈ v, x ≤ P + 3 + v.length

theorem hd_sum_length_ge (vs : List (List ℕ)) (h : ∀ v ∈ vs, 1 ≤ v.length) : vs.length ≤ vs.flatten.length := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
      have := h v (List.mem_cons_self ..)
      have := ih fun w hw => h w (List.mem_cons_of_mem _ hw)
      simp only [List.flatten_cons, List.length_append, List.length_cons]; omega

theorem hd_le_flatten_length {vs : List (List ℕ)} {v : List ℕ} (hv : v ∈ vs) : v.length ≤ vs.flatten.length := by
  rw [List.length_flatten]
  exact List.le_sum_of_mem (List.mem_map_of_mem hv)

/-- **The fold of the rewritten tokens keeps its bounds**, for numbers of the tree at most `M` and a new node at
most `P`, `M ≤ P`. -/
theorem hdGood (M P : ℕ) (s₀ : HdS) (hMP : M ≤ P) (hp : s₀.2.1 ≤ P) :
    hdAlg.FoldGood M (fun _ => HdQV P) (fun _ s => s = s₀) List.length 5 where
  monoV := fun _ _ h => h
  monoS := fun _ _ h => h
  v₀ := fun _ => ⟨by simp [hdAlg], fun x hx => by
    simp only [hdAlg, List.mem_cons, List.not_mem_nil, or_false] at hx
    show x ≤ P + 3 + 2
    omega⟩
  eq := by
    intro n vs s hv hs
    subst hs
    refine ⟨?_, by show (hdEqP.run _).2 = _; rw [hdEqP_run]⟩
    show HdQV P (hdEqP.run (vs, s)).1
    rw [hdEqP_run]
    have hge := hd_sum_length_ge vs fun v hv' => (hv v hv').1
    refine ⟨by simp, fun x hx => ?_⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at hx ⊢
    rcases List.mem_append.1 hx with hx | hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
    · obtain ⟨v, hv', hxv⟩ := List.mem_flatten.1 hx
      have := (hv v hv').2 x hxv
      have := hd_le_flatten_length hv'
      omega
  cross := by
    intro n f v s hf1 hf2 hv hs
    subst hs
    refine ⟨?_, by show (hdCrossP.run _).2 = _; rw [hdCrossP_run]⟩
    show HdQV P (hdCrossP.run (f, v, s)).1
    rw [hdCrossP_run]
    obtain ⟨q1, q2⟩ := hv
    refine ⟨by simp [hdCross], fun x hx => ?_⟩
    simp only [List.length_append, hdCross, List.length_cons, List.length_nil] at hx ⊢
    rcases List.mem_append.1 hx with hx | hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      have hb : ∀ b : Bool, b.toNat ≤ 1 := Bool.toNat_le
      rcases hx with rfl | rfl | rfl | rfl
      · omega
      · omega
      · split_ifs <;> omega
      · have := hb (if f.1 = s.1 then (if s.2.2 then false else f.2.2) else f.2.2); omega
    · have := q2 x hx; omega
  readout := by
    intro n f s h1 h2 h3 h4 hs
    subst hs
    refine ⟨⟨?_, fun x hx => ?_⟩, by show (hdReadoutP.run _).2 = _; rw [hdReadoutP_run]⟩
    · show 1 ≤ (hdReadoutP.run (f, s)).1.length
      rw [hdReadoutP_run]; simp
    · change x ∈ (hdReadoutP.run (f, s)).1 at hx
      show x ≤ P + 3 + (hdReadoutP.run (f, s)).1.length
      rw [hdReadoutP_run] at hx ⊢
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      simp only [List.length_cons, List.length_nil]
      omega
  corner := by
    intro n c s h1 hs
    subst hs
    refine ⟨⟨?_, fun x hx => ?_⟩, by show (hdCornerP.run _).2 = _; rw [hdCornerP_run]⟩
    · show 1 ≤ (hdCornerP.run (c, s)).1.length
      rw [hdCornerP_run]; simp
    · change x ∈ (hdCornerP.run (c, s)).1 at hx
      show x ≤ P + 3 + (hdCornerP.run (c, s)).1.length
      rw [hdCornerP_run] at hx ⊢
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      simp only [List.length_cons, List.length_nil]
      omega
  μv₀ := by simp [hdAlg]
  μeq := by
    intro n vs s _ _
    show (hdEqP.run (vs, s)).1.length ≤ _
    rw [hdEqP_run]; simp [List.length_flatten]
  μcross := by
    intro n f v s _ _
    show (hdCrossP.run (f, v, s)).1.length ≤ _
    rw [hdCrossP_run]; simp [hdCross]
  μreadout := by
    intro f s
    show (hdReadoutP.run (f, s)).1.length ≤ _
    rw [hdReadoutP_run]; simp
  μcorner := by
    intro x s
    show (hdCornerP.run (x, s)).1.length ≤ _
    rw [hdCornerP_run]; simp

/-- The bound of the bits of a value or state of the fold of the rewritten tokens. -/
def hdB (Y : ℕ) : ℕ := 2 * (Y * (Y + 1) + 1) + 3 * Y + 3

theorem hd_budget_poly (Y : ℕ) (hY : 1 ≤ Y) :
    2 * (2 * (Y * (Y + 1) + 1)) + 1 +
      (2 * (2 * (Y * (16 * (Y + 1) + 2 * (Y * (hdB Y + 1) + 1) + 8 + 1) + 1)) + 1 +
        (2 * (hdB Y + 1) + 1 + hdB Y)) ≤ 10 ^ 6 * Y ^ 4 := by
  have h1 : 1 ≤ Y ^ 4 := Nat.one_le_pow _ _ hY
  have h2 : Y ≤ Y ^ 4 := by simpa using Nat.pow_le_pow_right hY (show 1 ≤ 4 by omega)
  have h3 : Y ^ 2 ≤ Y ^ 4 := Nat.pow_le_pow_right hY (by omega)
  have h4 : Y ^ 3 ≤ Y ^ 4 := Nat.pow_le_pow_right hY (by omega)
  unfold hdB
  ring_nf
  omega

/-- **The machine of the rewritten tokens.** -/
def hdTreeP : Program (RTree × HdS) (List ℕ × HdS) (FoldAlg.foldTreeInBits hdSBits) (prodBitEncoding LNB hdSBits) :=
  hdAlg.treeP (0, 0, false) (10 ^ 14) 4

theorem hdTreeP_run (t : RTree) (s : HdS) : hdTreeP.run (t, s) = (hdTree s t, s) := by
  set sz := (FoldAlg.foldTreeInBits hdSBits).size (t, s) with hsz
  set M := t.code.foldr max 0 + 1 with hM
  set P := M + s.2.1 with hP
  set Y := 100 * (sz + 1) with hY
  have hsz' : sz = 2 * LNB.size t.code + 1 + hdSBits.size s := by
    simp only [hsz, FoldAlg.foldTreeInBits, prodBitEncoding_size]; rfl
  have hss : hdSBits.size s = 2 * NB.size s.1 + 1 + (2 * NB.size s.2.1 + 1 + BB.size s.2.2) := by
    simp only [hdSBits, prodBitEncoding_size]
  have hL : t.code.length ≤ LNB.size t.code := length_le_listBitEncodingSize natBitEncoding t.code
  have hm : Nat.size (t.code.foldr max 0) ≤ sz := by
    rcases foldr_max_mem t.code with h | h
    · rw [h]; simp
    · have := elementSize_le_listBitEncodingSize natBitEncoding h
      rw [natBitEncoding_size_eq_natSize] at this
      change Nat.size _ ≤ LNB.size t.code at this
      omega
  have hp1 : Nat.size s.2.1 ≤ sz := by
    have : NB.size s.2.1 = Nat.size s.2.1 := natBitEncoding_size_eq_natSize _
    omega
  have hMs : Nat.size M ≤ sz + 1 := by
    show Nat.size (t.code.foldr max 0 + 1) ≤ sz + 1
    have := natSize_add_le (t.code.foldr max 0) 1
    have : Nat.size 1 = 1 := by decide
    omega
  have hPs : Nat.size P ≤ sz + 2 := by
    show Nat.size (M + s.2.1) ≤ sz + 2
    have := natSize_add_le M s.2.1
    have : max (Nat.size M) (Nat.size s.2.1) ≤ sz + 1 := max_le hMs (by omega)
    omega
  have hbits : ∀ y ≤ P + (3 + 30 * t.code.length), Nat.size y ≤ Y := by
    intro y hy
    have a1 := natSize_add_le P (3 + 30 * t.code.length)
    have a3 := natSize_le_self_nat (3 + 30 * t.code.length)
    have := Nat.size_le_size hy
    have : max (Nat.size P) (Nat.size (3 + 30 * t.code.length)) ≤ 31 * sz + 3 := max_le (by omega) (by omega)
    omega
  have hrun := hdAlg.treeP_run (0, 0, false) (10 ^ 14) 4 t s M (hdB Y) (hdGood M P s (by omega) (by omega)) rfl
    (by omega) (fun y hy => (le_foldr_max_nat hy).trans (by omega))
    (fun n hn v hv hμ => by
      obtain ⟨q1, q2⟩ := hv
      have hlen : v.length ≤ Y := by omega
      have hel : ∀ x ∈ v, NB.size x ≤ Y := by
        intro x hx
        rw [natBitEncoding_size_eq_natSize]
        exact hbits x ((q2 x hx).trans (by omega))
      have hz := listBitEncoding_size_le natBitEncoding v Y hel
      have : v.length * (Y + 1) ≤ Y * (Y + 1) := Nat.mul_le_mul_right _ hlen
      show (listBitEncoding natBitEncoding).size v ≤ hdB Y
      unfold hdB
      omega)
    (fun n hn s' hs' => by
      rw [hs']
      show hdSBits.size s ≤ hdB Y
      have : BB.size s.2.2 ≤ 3 := by cases s.2.2 <;> decide
      unfold hdB; omega)
    (by
      have hb4 := hd_budget_poly Y (by omega)
      have hst : FoldAlg.foldStateBound M t.code.length (hdB Y) ≤
          2 * (2 * (Y * (Y + 1) + 1)) + 1 +
            (2 * (2 * (Y * (16 * (Y + 1) + 2 * (Y * (hdB Y + 1) + 1) + 8 + 1) + 1)) + 1 +
              (2 * (hdB Y + 1) + 1 + hdB Y)) := by
        unfold FoldAlg.foldStateBound
        have hl : t.code.length ≤ Y := by omega
        have hs : Nat.size M ≤ Y := by omega
        gcongr
      have e : 10 ^ 6 * Y ^ 4 = 10 ^ 14 * (sz + 1) ^ 4 := by rw [hY]; ring
      rw [← hsz]
      omega)
  rw [hdTreeP, hrun, hdAlg_tree]

/-- The rewritten tree, as a function of the tree and the state. -/
def hdRewrite (x : RTree × HdS) : RTree :=
  if x.2.2.2 then x.1.flipKey x.2.1 x.2.2.1 else x.1.setNode x.2.1 x.2.2.1

theorem hdTree_rewrite (x : RTree × HdS) : hdTree x.2 x.1 = (hdRewrite x).code := by
  obtain ⟨t, κ, p', fl⟩ := x
  cases fl
  · exact hdTree_setNode κ p' t
  · exact hdTree_flipKey κ p' t

/-- **The machine of the rewritten tree.** -/
def hdRewriteP : Program (RTree × HdS) RTree (FoldAlg.foldTreeInBits hdSBits) rtreeBits :=
  rtreeP ((projectFirst LNB hdSBits).comp hdTreeP) hdRewrite fun x => by
    obtain ⟨t, s⟩ := x
    simp only [Program.comp_run, Function.comp_apply, hdTreeP_run, projectFirst_run]
    exact hdTree_rewrite (t, s)

theorem hdRewriteP_run (x : RTree × HdS) : hdRewriteP.run x = hdRewrite x := rfl

section Gen

variable {J : Type} {eJ : BitEncoding J}

/-- **The node of the crossings with the key `κ` replaced by `p'`** (`RTree.setNode`), by a machine. -/
def setNodeP (t : Program J RTree eJ rtreeBits) (κ p' : Program J ℕ eJ NB) : Program J RTree eJ rtreeBits :=
  hdRewriteP.comp (t.fanout (κ.fanout (p'.fanout (constant _ BB false))))

@[simp] theorem setNodeP_run (t : Program J RTree eJ rtreeBits) (κ p' : Program J ℕ eJ NB) (j : J) :
    (setNodeP t κ p').run j = (t.run j).setNode (κ.run j) (p'.run j) := by
  simp [setNodeP, hdRewriteP_run, hdRewrite]

/-- **The crossings with the key `κ` read by the passage on the node `p'`** (`RTree.flipKey`), by a machine. -/
def flipKeyP (t : Program J RTree eJ rtreeBits) (κ p' : Program J ℕ eJ NB) : Program J RTree eJ rtreeBits :=
  hdRewriteP.comp (t.fanout (κ.fanout (p'.fanout (constant _ BB true))))

@[simp] theorem flipKeyP_run (t : Program J RTree eJ rtreeBits) (κ p' : Program J ℕ eJ NB) (j : J) :
    (flipKeyP t κ p').run j = (t.run j).flipKey (κ.run j) (p'.run j) := by
  simp [flipKeyP, hdRewriteP_run, hdRewrite]

end Gen

/-! ## A corner leaf replaced, the crossing above it -/

mutual
theorem substCorner_eq_sb (cn : ℕ) (new : RTree) : ∀ t : RTree,
    RTree.substCorner cn new t = RTree.sbSubstCorner cn new t
  | .equality cs => by rw [RTree.substCorner, RTree.sbSubstCorner, substCornerF_eq_sb cn new cs]
  | .crossing key p inv c => by rw [RTree.substCorner, RTree.sbSubstCorner, substCorner_eq_sb cn new c]
  | .readout key k p d => by rw [RTree.substCorner, RTree.sbSubstCorner]
  | .corner c => by rw [RTree.substCorner, RTree.sbSubstCorner]

theorem substCornerF_eq_sb (cn : ℕ) (new : RTree) : ∀ cs : RForest,
    RForest.substCorner cn new cs = RForest.sbSubstCorner cn new cs
  | .nil => by rw [RForest.substCorner, RForest.sbSubstCorner]
  | .cons t rest => by
      rw [RForest.substCorner, RForest.sbSubstCorner, substCorner_eq_sb cn new t, substCornerF_eq_sb cn new rest]
end

theorem isCornerOf_eq (cn : ℕ) (t : RTree) : t.isCornerOf cn = decide (t.cornerName? = some cn) := by
  cases t with
  | corner c => by_cases h : c = cn <;> simp [RTree.isCornerOf, RTree.cornerName?, h]
  | _ => simp [RTree.isCornerOf, RTree.cornerName?]

mutual
theorem cornerCrossing_eq_crossAt (cn : ℕ) : ∀ t : RTree, t.cornerCrossing cn = t.crossAt cn
  | .equality cs => by rw [RTree.cornerCrossing, RTree.crossAt, cornerCrossingF_eq_crossAt cn cs]
  | .crossing key p inv c => by
      rw [RTree.cornerCrossing, RTree.crossAt, isCornerOf_eq, cornerCrossing_eq_crossAt cn c]
      by_cases h : c.cornerName? = some cn <;> simp [h]
  | .readout key k p d => by rw [RTree.cornerCrossing, RTree.crossAt]
  | .corner c => by rw [RTree.cornerCrossing, RTree.crossAt]

theorem cornerCrossingF_eq_crossAt (cn : ℕ) : ∀ cs : RForest, cs.cornerCrossing cn = cs.crossAt cn
  | .nil => by rw [RForest.cornerCrossing, RForest.crossAt]
  | .cons t rest => by
      rw [RForest.cornerCrossing, RForest.crossAt, cornerCrossing_eq_crossAt cn t,
        cornerCrossingF_eq_crossAt cn rest]
      rcases t.crossAt cn with _ | x <;> rfl
end

end SymPlGH.Paper.Section14Record
