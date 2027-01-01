module

public import SymPlGH.Paper.Section14RecordProgramVisitHost
public import SymPlGH.Paper.Section14RecordProgramVacAt

/-!
# The trees after the visit by a machine (proof of Theorem 14.10, `The diagram`)

The tree with the crossing `κ` removed and the crossings on the legs of the visited corners
(`RTree.visitLeaves g P (RTree.dropKey κ t)`) is read off its tokens, a fold of the tree (`vlAlg`) whose state holds
`κ`, `P` and the table of the keys of the corner leaves. `vlTreeP` computes it on every tree and table
(`vlTreeP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run flattenProgram flattenProgram_run eqP eqP_run mapWithProgram
  mapWithProgram_run entProgram entProgram_run memP memP_run lookupDP lookupDP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run)

/-- The table of the keys of the corner leaves. -/
abbrev VlTab := List (ℕ × ℕ)
abbrev vlTabBits : BitEncoding VlTab := listBitEncoding (prodBitEncoding NB NB)
/-- The state of the fold: the key removed, the node of the new crossings and the table. -/
abbrev VlS := ℕ × ℕ × VlTab
abbrev vlSBits : BitEncoding VlS := prodBitEncoding NB (prodBitEncoding NB vlTabBits)

section Rules

variable {I : Type} {eI : BitEncoding I} (s : Program I VlS eI vlSBits)

def vlKP : Program I ℕ eI NB := (projectFirst NB _).comp s
def vlPP : Program I ℕ eI NB := (projectFirst NB vlTabBits).comp ((projectSecond NB _).comp s)
def vlTP : Program I VlTab eI vlTabBits := (projectSecond NB vlTabBits).comp ((projectSecond NB _).comp s)

end Rules

/-- **The fold of the trees after the visit.** -/
def vlAlg : FoldAlg (List ℕ) VlS LNB vlSBits where
  v₀ := [3, 0]
  eqP :=
    let vs : Program (List (List ℕ) × VlS) (List (List ℕ)) _ (listBitEncoding LNB) := projectFirst _ vlSBits
    (appP (numsP [natProgram 0, lengthProgram vs]) (flattenProgram vs)).fanout (projectSecond _ vlSBits)
  crossProgram :=
    let e := prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB BB)) (prodBitEncoding LNB vlSBits)
    let key : Program _ ℕ e NB := (projectFirst NB _).comp (projectFirst _ _)
    let p : Program _ ℕ e NB := (projectFirst NB BB).comp ((projectSecond NB _).comp (projectFirst _ _))
    let inv : Program _ Bool e BB := (projectSecond NB BB).comp ((projectSecond NB _).comp (projectFirst _ _))
    let v : Program _ (List ℕ) e LNB := (projectFirst LNB vlSBits).comp (projectSecond _ _)
    let s : Program _ VlS e vlSBits := (projectSecond LNB vlSBits).comp (projectSecond _ _)
    (ifProgram (eqP key (vlKP s)) v (appP (numsP [natProgram 1, key, p, boolNatP inv]) v)).fanout s
  readoutP :=
    let e := prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB NB))) vlSBits
    let f := projectFirst (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB NB))) vlSBits
    let x1 : Program _ ℕ e NB := (projectFirst NB _).comp f
    let x2 : Program _ ℕ e NB := (projectFirst NB _).comp ((projectSecond NB _).comp f)
    let x3 : Program _ ℕ e NB := (projectFirst NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp f))
    let x4 : Program _ ℕ e NB := (projectSecond NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp f))
    (numsP [natProgram 2, x1, x2, x3, x4]).fanout (projectSecond _ vlSBits)
  cornerP :=
    let c : Program (ℕ × VlS) ℕ (prodBitEncoding NB vlSBits) NB := projectFirst NB vlSBits
    let s : Program (ℕ × VlS) VlS (prodBitEncoding NB vlSBits) vlSBits := projectSecond NB vlSBits
    let t := vlTP s
    (ifProgram (memP c (mapWithProgram t ((projectFirst NB NB).comp (entProgram _))))
      (numsP [natProgram 1, lookupDP c t (natProgram 0), vlPP s, natProgram 1, natProgram 3, c]) (numsP [natProgram 3, c])).fanout s

theorem vlAlg_eq (vs : List (List ℕ)) (s : VlS) : vlAlg.eqP.run (vs, s) = (0 :: vs.length :: vs.flatten, s) := by
  simp [vlAlg]

theorem vlAlg_cross (f : ℕ × ℕ × Bool) (v : List ℕ) (s : VlS) :
    vlAlg.crossProgram.run (f, v, s) = (if f.1 = s.1 then v else 1 :: f.1 :: f.2.1 :: f.2.2.toNat :: v, s) := by
  simp only [vlAlg, Program.fanout_run, ifProgram_run, eqP_run, Program.comp_run, projectFirst_run, projectSecond_run,
    vlKP, appP_run, numsP_run, natProgram_run]
  obtain ⟨a, b, c⟩ := f
  by_cases h : a = s.1 <;> cases c <;> simp [h, boolNatP]

theorem vlAlg_readout (f : ℕ × ℕ × ℕ × ℕ) (s : VlS) :
    vlAlg.readoutP.run (f, s) = ([2, f.1, f.2.1, f.2.2.1, f.2.2.2], s) := by
  simp [vlAlg]

theorem lookup_isSome_iff (t : VlTab) (c : ℕ) : (t.lookup c).isSome ↔ c ∈ t.map Prod.fst := by
  induction t with
  | nil => simp
  | cons a t ih =>
    obtain ⟨x, y⟩ := a
    by_cases h : c = x
    · subst h; simp [List.lookup]
    · have hb : (c == x) = false := beq_false_of_ne h
      simp [List.lookup, hb, ih, h]

theorem vlAlg_corner (c : ℕ) (s : VlS) :
    vlAlg.cornerP.run (c, s) =
      ((match s.2.2.lookup c with
        | some κ => [1, κ, s.2.1, 1, 3, c]
        | none => [3, c]), s) := by
  simp only [vlAlg, Program.fanout_run, ifProgram_run, memP_run, mapWithProgram_run, vlTP, vlPP, Program.comp_run,
    projectFirst_run, projectSecond_run, entProgram_run, numsP_run, natProgram_run, lookupDP_run]
  rcases h : s.2.2.lookup c with _ | κ
  · have : c ∉ s.2.2.map Prod.fst := by
      intro hm; have := (lookup_isSome_iff s.2.2 c).2 hm; rw [h] at this; exact absurd this (by simp)
    simp [this]
  · have : c ∈ s.2.2.map Prod.fst := (lookup_isSome_iff s.2.2 c).1 (by rw [h]; rfl)
    simp [this, h]

/-- The tree after the visit: the crossing `κ` removed, the crossings on the legs of the corners of the table. -/
def vlTree (s : VlS) (t : RTree) : RTree := RTree.visitLeaves (fun c => s.2.2.lookup c) s.2.1 (RTree.dropKey s.1 t)

mutual
theorem vlAlg_tree : ∀ (t : RTree) (s : VlS), vlAlg.tree t s = ((vlTree s t).code, s)
  | .equality cs, s => by
    rw [FoldAlg.tree, vlAlg_forest cs s, vlAlg_eq]
    obtain ⟨h1, h2⟩ := vlForest_code cs s
    rw [List.length_map, h1, h2]
    rfl
  | .crossing key p inv c, s => by
    rw [FoldAlg.tree, vlAlg_tree c s, vlAlg_cross]
    by_cases h : key = s.1
    · simp [vlTree, RTree.dropKey, h]
    · simp [vlTree, RTree.dropKey, RTree.visitLeaves, h, RTree.code]
  | .readout key k' p d, s => by
    rw [FoldAlg.tree, vlAlg_readout]
    simp [vlTree, RTree.dropKey, RTree.visitLeaves, RTree.code]
  | .corner c, s => by
    rw [FoldAlg.tree, vlAlg_corner]
    simp only [vlTree, RTree.dropKey, RTree.visitLeaves]
    rcases s.2.2.lookup c with _ | κ <;> simp [RTree.code]

theorem vlAlg_forest : ∀ (cs : RForest) (s : VlS),
    vlAlg.forest cs s = (cs.trees.map fun t => (vlTree s t).code, s)
  | .nil, s => rfl
  | .cons t rest, s => by
    simp only [FoldAlg.forest, vlAlg_tree t s, vlAlg_forest rest s, RForest.trees, List.map_cons]

theorem vlForest_code : ∀ (cs : RForest) (s : VlS),
    cs.trees.length = (RForest.visitLeaves (fun c => s.2.2.lookup c) s.2.1 (RForest.dropKey s.1 cs)).length ∧
      (cs.trees.map fun t => (vlTree s t).code).flatten =
        (RForest.visitLeaves (fun c => s.2.2.lookup c) s.2.1 (RForest.dropKey s.1 cs)).code
  | .nil, _ => ⟨rfl, rfl⟩
  | .cons t rest, s => by
    obtain ⟨h1, h2⟩ := vlForest_code rest s
    refine ⟨by simp [RForest.trees, RForest.dropKey, RForest.visitLeaves, RForest.length, h1], ?_⟩
    simp only [RForest.trees, List.map_cons, List.flatten_cons, RForest.dropKey, RForest.visitLeaves,
      RForest.code] at h2 ⊢
    rw [h2]
    rfl
end

/-! ## The machine -/

/-- The largest number of a table. -/
def vlTabMax (t : VlTab) : ℕ := (t.flatMap fun x => [x.1, x.2]).foldr max 0

theorem lookup_le_tabMax {t : VlTab} {c κ : ℕ} (h : t.lookup c = some κ) : κ ≤ vlTabMax t := by
  induction t with
  | nil => simp at h
  | cons a t ih =>
    obtain ⟨x, y⟩ := a
    unfold vlTabMax
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.foldr_cons]
    by_cases hc : c = x
    · subst hc; simp [List.lookup] at h; subst h; omega
    · have hb : (c == x) = false := beq_false_of_ne hc
      simp only [List.lookup, hb] at h
      have := ih h
      unfold vlTabMax at this
      omega

/-- The bound of a value: nonempty, its numbers at most `Mx` plus its length. -/
def VlQV (Mx : ℕ) (_ : ℕ) (v : List ℕ) : Prop := 1 ≤ v.length ∧ ∀ x ∈ v, x ≤ Mx + v.length

theorem vl_sum_length_ge (vs : List (List ℕ)) (h : ∀ v ∈ vs, 1 ≤ v.length) : vs.length ≤ vs.flatten.length := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
      have := h v (List.mem_cons_self ..)
      have := ih fun w hw => h w (List.mem_cons_of_mem _ hw)
      simp only [List.flatten_cons, List.length_append, List.length_cons]; omega

theorem vl_le_flatten_length {vs : List (List ℕ)} {v : List ℕ} (hv : v ∈ vs) : v.length ≤ vs.flatten.length := by
  rw [List.length_flatten]
  exact List.le_sum_of_mem (List.mem_map_of_mem hv)

theorem vlGood (M : ℕ) (s₀ : VlS) :
    vlAlg.FoldGood M (VlQV (M + s₀.1 + s₀.2.1 + vlTabMax s₀.2.2 + 3)) (fun _ s => s = s₀) List.length 6 where
  monoV := fun _ _ h => h
  monoS := fun _ _ h => h
  v₀ := fun _ => ⟨by simp [vlAlg], fun x hx => by
    simp only [vlAlg, List.mem_cons, List.not_mem_nil, or_false] at hx
    omega⟩
  eq := by
    intro n vs s hv hs
    subst hs
    rw [vlAlg_eq]
    refine ⟨⟨by simp, fun x hx => ?_⟩, rfl⟩
    have hge := vl_sum_length_ge vs fun v hv' => (hv v hv').1
    simp only [List.length_cons, List.mem_cons] at hx ⊢
    rcases hx with rfl | rfl | hx
    · omega
    · omega
    · obtain ⟨l, hl, hxl⟩ := List.mem_flatten.1 hx
      have := (hv l hl).2 x hxl
      have := vl_le_flatten_length hl
      omega
  cross := by
    intro n f v s hf1 hf2 hv hs
    subst hs
    rw [vlAlg_cross]
    obtain ⟨q1, q2⟩ := hv
    refine ⟨⟨by split_ifs <;> simp <;> omega, fun x hx => ?_⟩, rfl⟩
    split_ifs at hx ⊢
    · exact q2 x hx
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
    rw [vlAlg_readout]
    refine ⟨⟨by simp, fun x hx => ?_⟩, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    omega
  corner := by
    intro n x s hx hs
    subst hs
    rw [vlAlg_corner]
    rcases h : s.2.2.lookup x with _ | κ
    · refine ⟨⟨by simp, fun y hy => ?_⟩, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      omega
    · have := lookup_le_tabMax h
      refine ⟨⟨by simp, fun y hy => ?_⟩, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      omega
  μv₀ := by simp [vlAlg]
  μeq := by
    intro n vs s _ _
    rw [vlAlg_eq]
    simp only [List.length_cons, List.length_flatten]
    omega
  μcross := by
    intro n f v s _ _
    rw [vlAlg_cross]
    split_ifs <;> simp
  μreadout := by intro f s; rw [vlAlg_readout]; simp
  μcorner := by intro x s; rw [vlAlg_corner]; split <;> simp

/-- The bound of the bits of a value or state of the fold of the trees after the visit. -/
def vlB (Y : ℕ) : ℕ := 2 * (2 * (Y * (Y + 1) + 1)) + 1 + 3 + 2 * Y + Y

theorem vl_budget_poly (Y : ℕ) (hY : 1 ≤ Y) :
    2 * (2 * (Y * (Y + 1) + 1)) + 1 +
      (2 * (2 * (Y * (16 * (Y + 1) + 2 * (Y * (vlB Y + 1) + 1) + 8 + 1) + 1)) + 1 +
        (2 * (vlB Y + 1) + 1 + vlB Y)) ≤ 10 ^ 6 * Y ^ 4 := by
  have h1 : 1 ≤ Y ^ 4 := Nat.one_le_pow _ _ hY
  have h2 : Y ≤ Y ^ 4 := by simpa using Nat.pow_le_pow_right hY (show 1 ≤ 4 by omega)
  have h3 : Y ^ 2 ≤ Y ^ 4 := Nat.pow_le_pow_right hY (by omega)
  have h4 : Y ^ 3 ≤ Y ^ 4 := Nat.pow_le_pow_right hY (by omega)
  unfold vlB
  ring_nf
  omega

/-- The budget of the machine of the trees after the visit. -/
def vlA : ℕ := 10 ^ 6 * 200 ^ 4

theorem tabMax_size_le (t : VlTab) : Nat.size (vlTabMax t) ≤ vlTabBits.size t := by
  show _ ≤ (listBitEncoding (prodBitEncoding NB NB)).size t
  unfold vlTabMax
  rcases foldr_max_mem (t.flatMap fun x => [x.1, x.2]) with h | h
  · rw [h]; simp
  · obtain ⟨x, hx, hm⟩ := List.mem_flatMap.1 h
    have hx' := elementSize_le_listBitEncodingSize (prodBitEncoding NB NB) hx
    rw [prodBitEncoding_size, natBitEncoding_size_eq_natSize, natBitEncoding_size_eq_natSize] at hx'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm <;> rw [hm] <;> omega

/-- The fold of the trees after the visit, by a machine. -/
def vlFoldP : Program (RTree × VlS) (List ℕ × VlS) (FoldAlg.foldTreeInBits vlSBits) (prodBitEncoding LNB vlSBits) :=
  vlAlg.treeP (0, 0, []) vlA 4

theorem vlFoldP_run (t : RTree) (s : VlS) : vlFoldP.run (t, s) = ((vlTree s t).code, s) := by
  set sz := (FoldAlg.foldTreeInBits vlSBits).size (t, s) with hsz
  set M := t.code.foldr max 0 + 1 with hM
  set Y := 200 * (sz + 1) with hY
  have hsz' : sz = 2 * LNB.size t.code + 1 + (2 * NB.size s.1 + 1 + (2 * NB.size s.2.1 + 1 + vlTabBits.size s.2.2)) := by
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
  have hs2 : Nat.size s.2.1 ≤ sz := by
    have : NB.size s.2.1 = Nat.size s.2.1 := natBitEncoding_size_eq_natSize s.2.1; omega
  have hs3 : Nat.size (vlTabMax s.2.2) ≤ sz := by have := tabMax_size_le s.2.2; omega
  have hbits : ∀ y ≤ M + s.1 + s.2.1 + vlTabMax s.2.2 + 3 + 36 * t.code.length, Nat.size y ≤ Y := by
    intro y hy
    have a1 := natSize_add_le_sum (M + s.1 + s.2.1 + vlTabMax s.2.2) (3 + 36 * t.code.length)
    have a2 := natSize_add_le_sum (M + s.1 + s.2.1) (vlTabMax s.2.2)
    have a3 := natSize_add_le_sum (M + s.1) s.2.1
    have a4 := natSize_add_le_sum M s.1
    have a5 := natSize_le_self_nat (3 + 36 * t.code.length)
    have := Nat.size_le_size hy
    rw [show M + s.1 + s.2.1 + vlTabMax s.2.2 + 3 + 36 * t.code.length =
      M + s.1 + s.2.1 + vlTabMax s.2.2 + (3 + 36 * t.code.length) by omega] at this
    omega
  have hrun := vlAlg.treeP_run (0, 0, []) vlA 4 t s M (vlB Y) (vlGood M s) rfl (by omega)
    (fun y hy => (le_foldr_max_nat hy).trans (by omega))
    (fun n hn v hv hμ => by
      obtain ⟨q1, q2⟩ := hv
      have hlen : v.length ≤ Y := by omega
      have hel : ∀ x ∈ v, NB.size x ≤ Y := by
        intro x hx
        rw [natBitEncoding_size_eq_natSize]
        exact hbits x ((q2 x hx).trans (by omega))
      have hz := listBitEncoding_size_le natBitEncoding v Y hel
      have : v.length * (Y + 1) ≤ Y * (Y + 1) := Nat.mul_le_mul_right _ hlen
      change (listBitEncoding natBitEncoding).size v ≤ _
      unfold vlB
      omega)
    (fun n hn s' hs' => by
      subst hs'
      simp only [vlSBits, prodBitEncoding_size]
      unfold vlB
      omega)
    (by
      have hb4 := vl_budget_poly Y (by omega)
      have hst : FoldAlg.foldStateBound M t.code.length (vlB Y) ≤
          2 * (2 * (Y * (Y + 1) + 1)) + 1 +
            (2 * (2 * (Y * (16 * (Y + 1) + 2 * (Y * (vlB Y + 1) + 1) + 8 + 1) + 1)) + 1 +
              (2 * (vlB Y + 1) + 1 + vlB Y)) := by
        unfold FoldAlg.foldStateBound
        have hl : t.code.length ≤ Y := by omega
        have hs : Nat.size M ≤ Y := by omega
        gcongr
      have e : 10 ^ 6 * Y ^ 4 = vlA * (sz + 1) ^ 4 := by rw [hY]; unfold vlA; ring
      rw [← hsz]
      omega)
  rw [vlFoldP, hrun, vlAlg_tree]

/-- **The tree after the visit by a machine.** -/
def vlTreeP : Program (RTree × VlS) RTree (FoldAlg.foldTreeInBits vlSBits) rtreeBits :=
  rtreeP ((projectFirst LNB vlSBits).comp vlFoldP) (fun x => vlTree x.2 x.1) fun x => by
    obtain ⟨t, s⟩ := x
    simp only [Program.comp_run, projectFirst_run, vlFoldP_run]

@[simp] theorem vlTreeP_run (t : RTree) (s : VlS) : vlTreeP.run (t, s) = vlTree s t := rfl

end SymPlGH.Paper.Section14Record
