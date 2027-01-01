module

public import SymPlGH.Paper.Section14RecordProgramShadedSubst
public import SymPlGH.Paper.Section14RecordMoveWBTermVacRec

/-!
# The joined crossing in a tree by a machine (proof of Theorem 14.10, `The content`)

The tree with the crossing just above the corner leaf `k` replaced by the joined crossing `κQ` on the node `pQ`, or
with the joined crossing put above that leaf (`RTree.vacAt`), is read off its tokens. The tokens are a fold of the
tree (`vaAlg`): with each subtree the tokens of the subtree after the change and whether it is the corner leaf `k`.
`vacAtP` computes it on every tree (`vacAtP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run flattenProgram flattenProgram_run eqP eqP_run mapWithProgram
  mapWithProgram_run entProgram entProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run)

/-- A value of the fold: the tokens after the change and whether the subtree is the corner leaf. -/
abbrev VaV := List ℕ × Bool
abbrev vaVBits : BitEncoding VaV := prodBitEncoding LNB BB
/-- The state of the fold: the corner leaf, the joined crossing and its node. -/
abbrev VaS := ℕ × ℕ × ℕ
abbrev vaSBits : BitEncoding VaS := prodBitEncoding NB (prodBitEncoding NB NB)

section Rules

variable {I : Type} {eI : BitEncoding I} (s : Program I VaS eI vaSBits)

/-- The corner leaf of the state. -/
def vaKP : Program I ℕ eI NB := (projectFirst NB _).comp s
/-- The joined crossing of the state. -/
def vaQP : Program I ℕ eI NB := (projectFirst NB NB).comp ((projectSecond NB _).comp s)
/-- The node of the joined crossing of the state. -/
def vaPP : Program I ℕ eI NB := (projectSecond NB NB).comp ((projectSecond NB _).comp s)

/-- The tokens of the joined crossing above the corner leaf `k`. -/
def vaJoinedP : Program I (List ℕ) eI LNB := numsP [natProgram 1, vaQP s, vaPP s, natProgram 0, natProgram 3, vaKP s]

@[simp] theorem vaJoinedP_run (i : I) :
    (vaJoinedP s).run i = [1, (s.run i).2.1, (s.run i).2.2, 0, 3, (s.run i).1] := by
  simp [vaJoinedP, vaKP, vaQP, vaPP]

end Rules

/-- **The fold of the joined crossing.** -/
def vaAlg : FoldAlg VaV VaS vaVBits vaSBits where
  v₀ := ([3, 0], false)
  eqP :=
    let vs : Program (List VaV × VaS) (List VaV) _ (listBitEncoding vaVBits) := projectFirst _ vaSBits
    ((appP (numsP [natProgram 0, lengthProgram vs]) (flattenProgram (mapWithProgram vs ((projectFirst LNB BB).comp (entProgram vaVBits))))).fanout
      (constant _ BB false)).fanout (projectSecond _ vaSBits)
  crossProgram :=
    let e := prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB BB)) (prodBitEncoding vaVBits vaSBits)
    let key : Program _ ℕ e NB := (projectFirst NB _).comp (projectFirst _ _)
    let p : Program _ ℕ e NB := (projectFirst NB BB).comp ((projectSecond NB _).comp (projectFirst _ _))
    let inv : Program _ Bool e BB := (projectSecond NB BB).comp ((projectSecond NB _).comp (projectFirst _ _))
    let v : Program _ VaV e vaVBits := (projectFirst vaVBits vaSBits).comp (projectSecond _ _)
    let s : Program _ VaS e vaSBits := (projectSecond vaVBits vaSBits).comp (projectSecond _ _)
    ((ifProgram ((projectSecond LNB BB).comp v) (vaJoinedP s)
      (appP (numsP [natProgram 1, key, p, boolNatP inv]) ((projectFirst LNB BB).comp v))).fanout
      (constant _ BB false)).fanout s
  readoutP :=
    let e := prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB NB))) vaSBits
    let f := projectFirst (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB NB))) vaSBits
    let x1 : Program _ ℕ e NB := (projectFirst NB _).comp f
    let x2 : Program _ ℕ e NB := (projectFirst NB _).comp ((projectSecond NB _).comp f)
    let x3 : Program _ ℕ e NB := (projectFirst NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp f))
    let x4 : Program _ ℕ e NB := (projectSecond NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp f))
    ((numsP [natProgram 2, x1, x2, x3, x4]).fanout (constant _ BB false)).fanout (projectSecond _ vaSBits)
  cornerP :=
    let c : Program (ℕ × VaS) ℕ (prodBitEncoding NB vaSBits) NB := projectFirst NB vaSBits
    let s : Program (ℕ × VaS) VaS (prodBitEncoding NB vaSBits) vaSBits := projectSecond NB vaSBits
    let hit := eqP c (vaKP s)
    ((ifProgram hit (vaJoinedP s) (numsP [natProgram 3, c])).fanout hit).fanout s

theorem vaAlg_eq (vs : List VaV) (s : VaS) :
    vaAlg.eqP.run (vs, s) = ((0 :: vs.length :: (vs.map Prod.fst).flatten, false), s) := by
  simp [vaAlg]

theorem vaAlg_cross (f : ℕ × ℕ × Bool) (v : VaV) (s : VaS) :
    vaAlg.crossProgram.run (f, v, s) =
      ((if v.2 then [1, s.2.1, s.2.2, 0, 3, s.1] else 1 :: f.1 :: f.2.1 :: f.2.2.toNat :: v.1, false), s) := by
  simp only [vaAlg, Program.fanout_run, ifProgram_run, Program.comp_run, Function.comp_apply, projectFirst_run,
    projectSecond_run, vaJoinedP_run, appP_run, numsP_run, natProgram_run, constant_run]
  obtain ⟨a, b, c⟩ := f
  cases v.2 <;> cases c <;> simp [boolNatP]

theorem vaAlg_readout (f : ℕ × ℕ × ℕ × ℕ) (s : VaS) :
    vaAlg.readoutP.run (f, s) = (([2, f.1, f.2.1, f.2.2.1, f.2.2.2], false), s) := by
  simp [vaAlg]

theorem vaAlg_corner (c : ℕ) (s : VaS) :
    vaAlg.cornerP.run (c, s) = ((if c = s.1 then [1, s.2.1, s.2.2, 0, 3, s.1] else [3, c], decide (c = s.1)), s) := by
  simp only [vaAlg, Program.fanout_run, ifProgram_run, eqP_run, vaKP, Program.comp_run, Function.comp_apply,
    projectFirst_run, projectSecond_run, vaJoinedP_run, numsP_run, natProgram_run]
  by_cases h : c = s.1 <;> simp [h]

theorem RTree.cornerName?_eq_some {t : RTree} {k : ℕ} (h : t.cornerName? = some k) : t = .corner k := by
  cases t <;> simp [RTree.cornerName?] at h
  subst h; rfl

mutual
theorem vaAlg_tree : ∀ (t : RTree) (s : VaS),
    vaAlg.tree t s = (((t.vacAt s.1 s.2.1 s.2.2).code, decide (t.cornerName? = some s.1)), s)
  | .equality cs, s => by
    rw [FoldAlg.tree, vaAlg_forest cs s, vaAlg_eq, show (RTree.equality cs).cornerName? = none from rfl]
    obtain ⟨h1, h2⟩ := RForest.vacAt_code cs s
    simp only [RTree.vacAt, RTree.code, List.length_map, h1, h2]
    simp
  | .crossing key p inv c, s => by
    rw [FoldAlg.tree, vaAlg_tree c s, vaAlg_cross, show (RTree.crossing key p inv c).cornerName? = none from rfl]
    by_cases h : c.cornerName? = some s.1
    · have hc := RTree.cornerName?_eq_some h
      simp only [h, decide_true, ite_true, RTree.vacAt]
      subst hc
      rfl
    · simp only [h, decide_false, Bool.false_eq_true, ite_false, RTree.vacAt]
      rfl
  | .readout key k' p d, s => by
    rw [FoldAlg.tree, vaAlg_readout]
    simp [RTree.vacAt, RTree.code, RTree.cornerName?]
  | .corner c, s => by
    rw [FoldAlg.tree, vaAlg_corner]
    by_cases h : c = s.1 <;> simp [RTree.vacAt, h, RTree.code, RTree.cornerName?]

theorem vaAlg_forest : ∀ (cs : RForest) (s : VaS),
    vaAlg.forest cs s = (cs.trees.map fun t => ((t.vacAt s.1 s.2.1 s.2.2).code, decide (t.cornerName? = some s.1)), s)
  | .nil, s => rfl
  | .cons t rest, s => by
    simp only [FoldAlg.forest, vaAlg_tree t s, vaAlg_forest rest s, RForest.trees, List.map_cons]

theorem RForest.vacAt_code : ∀ (cs : RForest) (s : VaS),
    cs.trees.length = (cs.vacAt s.1 s.2.1 s.2.2).length ∧
      ((cs.trees.map fun t => ((t.vacAt s.1 s.2.1 s.2.2).code, decide (t.cornerName? = some s.1))).map
        Prod.fst).flatten = (cs.vacAt s.1 s.2.1 s.2.2).code
  | .nil, _ => ⟨rfl, rfl⟩
  | .cons t rest, s => by
    obtain ⟨h1, h2⟩ := RForest.vacAt_code rest s
    refine ⟨by simp [RForest.trees, RForest.vacAt, RForest.length, h1], ?_⟩
    simp only [RForest.trees, List.map_cons, List.flatten_cons, RForest.vacAt, RForest.code] at h2 ⊢
    rw [h2]
end

/-! ## The machine -/

/-- The bound of a value: nonempty, its numbers at most `Mx` plus its length. -/
def VaQV (Mx : ℕ) (_ : ℕ) (v : VaV) : Prop := 1 ≤ v.1.length ∧ ∀ x ∈ v.1, x ≤ Mx + v.1.length

theorem va_sum_length_ge (vs : List VaV) (h : ∀ v ∈ vs, 1 ≤ v.1.length) :
    vs.length ≤ (vs.map Prod.fst).flatten.length := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
      have := h v (List.mem_cons_self ..)
      have := ih fun w hw => h w (List.mem_cons_of_mem _ hw)
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]; omega

theorem va_le_flatten_length {vs : List VaV} {v : VaV} (hv : v ∈ vs) :
    v.1.length ≤ (vs.map Prod.fst).flatten.length := by
  rw [List.length_flatten]
  exact List.le_sum_of_mem (List.mem_map_of_mem (List.mem_map_of_mem hv))

theorem va_flatten_length (vs : List VaV) :
    (vs.map Prod.fst).flatten.length = (vs.map fun v => v.1.length).sum := by
  rw [List.length_flatten, List.map_map]; rfl

theorem vaGood (M : ℕ) (s₀ : VaS) :
    vaAlg.FoldGood M (VaQV (M + s₀.1 + s₀.2.1 + s₀.2.2 + 3)) (fun _ s => s = s₀) (fun v => v.1.length) 6 where
  monoV := fun _ _ h => h
  monoS := fun _ _ h => h
  v₀ := fun _ => ⟨by simp [vaAlg], fun x hx => by
    simp only [vaAlg, List.mem_cons, List.not_mem_nil, or_false] at hx
    omega⟩
  eq := by
    intro n vs s hv hs
    subst hs
    rw [vaAlg_eq]
    refine ⟨⟨by simp, fun x hx => ?_⟩, rfl⟩
    have hge := va_sum_length_ge vs fun v hv' => (hv v hv').1
    simp only [List.length_cons, List.mem_cons] at hx ⊢
    rcases hx with rfl | rfl | hx
    · omega
    · omega
    · obtain ⟨l, hl, hxl⟩ := List.mem_flatten.1 hx
      obtain ⟨v, hv', rfl⟩ := List.mem_map.1 hl
      have := (hv v hv').2 x hxl
      have := va_le_flatten_length hv'
      omega
  cross := by
    intro n f v s hf1 hf2 hv hs
    subst hs
    rw [vaAlg_cross]
    refine ⟨⟨by split_ifs <;> simp, fun x hx => ?_⟩, rfl⟩
    obtain ⟨q1, q2⟩ := hv
    split_ifs at hx ⊢
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
    · simp only [List.length_cons, List.mem_cons] at hx ⊢
      have hb : f.2.2.toNat ≤ 1 := Bool.toNat_le _
      rcases hx with rfl | rfl | rfl | rfl | hx
      · omega
      · omega
      · omega
      · omega
      · have := q2 x hx
        omega
  readout := by
    intro n f s h1 h2 h3 h4 hs
    subst hs
    rw [vaAlg_readout]
    refine ⟨⟨by simp, fun x hx => ?_⟩, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    omega
  corner := by
    intro n x s hx hs
    subst hs
    rw [vaAlg_corner]
    refine ⟨⟨by split_ifs <;> simp, fun y hy => ?_⟩, rfl⟩
    split_ifs at hy ⊢ <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hy <;> omega
  μv₀ := by simp [vaAlg]
  μeq := by
    intro n vs s _ _
    rw [vaAlg_eq]
    simp only [List.length_cons, va_flatten_length]
    omega
  μcross := by
    intro n f v s _ _
    rw [vaAlg_cross]
    split_ifs <;> simp <;> omega
  μreadout := by intro f s; rw [vaAlg_readout]; simp
  μcorner := by intro x s; rw [vaAlg_corner]; split_ifs <;> simp

theorem natSize_add_le_sum (a b : ℕ) : Nat.size (a + b) ≤ Nat.size a + Nat.size b + 1 := by
  have := natSize_add_le a b
  omega

/-- The bound of the bits of a value or state of the fold of the joined crossing. -/
def vaB (Y : ℕ) : ℕ := 2 * (2 * (Y * (Y + 1) + 1)) + 1 + 3 + Y

theorem va_budget_poly (Y : ℕ) (hY : 1 ≤ Y) :
    2 * (2 * (Y * (Y + 1) + 1)) + 1 +
      (2 * (2 * (Y * (16 * (Y + 1) + 2 * (Y * (vaB Y + 1) + 1) + 8 + 1) + 1)) + 1 +
        (2 * (vaB Y + 1) + 1 + vaB Y)) ≤ 10 ^ 6 * Y ^ 4 := by
  have h1 : 1 ≤ Y ^ 4 := Nat.one_le_pow _ _ hY
  have h2 : Y ≤ Y ^ 4 := by simpa using Nat.pow_le_pow_right hY (show 1 ≤ 4 by omega)
  have h3 : Y ^ 2 ≤ Y ^ 4 := Nat.pow_le_pow_right hY (by omega)
  have h4 : Y ^ 3 ≤ Y ^ 4 := Nat.pow_le_pow_right hY (by omega)
  unfold vaB
  ring_nf
  omega

/-- The budget of the machine of the joined crossing. -/
def vaA : ℕ := 10 ^ 6 * 200 ^ 4

/-- The fold of the joined crossing, by a machine. -/
def vaTreeP : Program (RTree × VaS) (VaV × VaS) (FoldAlg.foldTreeInBits vaSBits) (prodBitEncoding vaVBits vaSBits) :=
  vaAlg.treeP (0, 0, 0) vaA 4

theorem vaTreeP_run (t : RTree) (s : VaS) :
    vaTreeP.run (t, s) = (((t.vacAt s.1 s.2.1 s.2.2).code, decide (t.cornerName? = some s.1)), s) := by
  set sz := (FoldAlg.foldTreeInBits vaSBits).size (t, s) with hsz
  set M := t.code.foldr max 0 + 1 with hM
  set Y := 200 * (sz + 1) with hY
  have hsz' : sz = 2 * LNB.size t.code + 1 + (2 * NB.size s.1 + 1 + (2 * NB.size s.2.1 + 1 + NB.size s.2.2)) := by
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
  have hs1 : Nat.size s.1 ≤ sz := by have : NB.size s.1 = Nat.size s.1 := natBitEncoding_size_eq_natSize s.1; omega
  have hs2 : Nat.size s.2.1 ≤ sz := by have : NB.size s.2.1 = Nat.size s.2.1 := natBitEncoding_size_eq_natSize s.2.1; omega
  have hs3 : Nat.size s.2.2 ≤ sz := by have : NB.size s.2.2 = Nat.size s.2.2 := natBitEncoding_size_eq_natSize s.2.2; omega
  have hbits : ∀ y ≤ M + s.1 + s.2.1 + s.2.2 + 3 + 36 * t.code.length, Nat.size y ≤ Y := by
    intro y hy
    have a1 := natSize_add_le_sum (M + s.1 + s.2.1 + s.2.2) (3 + 36 * t.code.length)
    have a2 := natSize_add_le_sum (M + s.1 + s.2.1) s.2.2
    have a3 := natSize_add_le_sum (M + s.1) s.2.1
    have a4 := natSize_add_le_sum M s.1
    have a5 := natSize_le_self_nat (3 + 36 * t.code.length)
    have := Nat.size_le_size hy
    rw [show M + s.1 + s.2.1 + s.2.2 + 3 + 36 * t.code.length =
      M + s.1 + s.2.1 + s.2.2 + (3 + 36 * t.code.length) by omega] at this
    omega
  have hrun := vaAlg.treeP_run (0, 0, 0) vaA 4 t s M (vaB Y) (vaGood M s) rfl (by omega)
    (fun y hy => (le_foldr_max_nat hy).trans (by omega))
    (fun n hn v hv hμ => by
      obtain ⟨q1, q2⟩ := hv
      have hlen : v.1.length ≤ Y := by omega
      have hel : ∀ x ∈ v.1, NB.size x ≤ Y := by
        intro x hx
        rw [natBitEncoding_size_eq_natSize]
        exact hbits x ((q2 x hx).trans (by omega))
      have hz := listBitEncoding_size_le natBitEncoding v.1 Y hel
      have : v.1.length * (Y + 1) ≤ Y * (Y + 1) := Nat.mul_le_mul_right _ hlen
      have hb : BB.size v.2 ≤ 3 := by cases v.2 <;> decide
      simp only [vaVBits, prodBitEncoding_size]
      change 2 * (listBitEncoding natBitEncoding).size v.1 + 1 + BB.size v.2 ≤ _
      unfold vaB
      omega)
    (fun n hn s' hs' => by
      subst hs'
      simp only [vaSBits, prodBitEncoding_size]
      unfold vaB
      omega)
    (by
      have hb4 := va_budget_poly Y (by omega)
      have hst : FoldAlg.foldStateBound M t.code.length (vaB Y) ≤
          2 * (2 * (Y * (Y + 1) + 1)) + 1 +
            (2 * (2 * (Y * (16 * (Y + 1) + 2 * (Y * (vaB Y + 1) + 1) + 8 + 1) + 1)) + 1 +
              (2 * (vaB Y + 1) + 1 + vaB Y)) := by
        unfold FoldAlg.foldStateBound
        have hl : t.code.length ≤ Y := by omega
        have hs : Nat.size M ≤ Y := by omega
        gcongr
      have e : 10 ^ 6 * Y ^ 4 = vaA * (sz + 1) ^ 4 := by rw [hY]; unfold vaA; ring
      rw [← hsz]
      omega)
  rw [vaTreeP, hrun, vaAlg_tree]

/-- **The machine of the joined crossing in a tree.** -/
def vacAtP : Program (RTree × VaS) RTree (FoldAlg.foldTreeInBits vaSBits) rtreeBits :=
  rtreeP ((projectFirst LNB BB).comp ((projectFirst vaVBits vaSBits).comp vaTreeP))
    (fun x => x.1.vacAt x.2.1 x.2.2.1 x.2.2.2) fun x => by
      obtain ⟨t, s⟩ := x
      simp only [Program.comp_run, projectFirst_run, vaTreeP_run]

@[simp] theorem vacAtP_run (t : RTree) (k κQ pQ : ℕ) : vacAtP.run (t, k, κQ, pQ) = t.vacAt k κQ pQ := rfl

end SymPlGH.Paper.Section14Record
