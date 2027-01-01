module

public import SymPlGH.Paper.Section14RecordProgramClearData
public import SymPlGH.Paper.Section14RecordProgramOpsTreeLists

/-!
# The contour of a cleared tree with corners and gaps, by machines (proof of Theorem 14.10, `Clearing`)

A token of the contour of a cleared tree (`CTok`) is written as a tag and its numbers (`cTokBits`). The tokens of a
tree are a list read off it (`toksRules`, `ctoksP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (singleProgram singleProgram_run)

/-! ## The encoding of the tokens -/

/-- The number of a side of an item. -/
def ctokSide : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2

theorem sideCode_injective : Function.Injective ctokSide := by
  intro a b h; rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> simp_all [ctokSide]

theorem sideCode_le (s : Option Bool) : ctokSide s ≤ 2 := by rcases s with _ | _ | _ <;> simp [ctokSide]

/-- **The tag and numbers of a token.** -/
def CTok.code : CTok → ℕ × List ℕ
  | .item it => (0, [it.key, ctokSide it.side, it.node])
  | .corner c => (1, [c])
  | .gap none => (2, [])
  | .gap (some p) => (3, [p])

theorem CTok.code_injective : Function.Injective CTok.code := by
  intro a b h
  rcases a with ⟨k, s, p⟩ | c | _ | p <;> rcases b with ⟨k', s', p'⟩ | c' | _ | p' <;>
    simp_all [CTok.code, sideCode_injective.eq_iff]

/-- **The encoding of a token.** -/
def cTokBits : BitEncoding CTok := injBits (prodBitEncoding NB LNB) CTok.code CTok.code_injective

theorem cTokBits_size (t : CTok) : cTokBits.size t = (prodBitEncoding NB LNB).size t.code := rfl

/-- A token from a program of its tag and numbers. -/
def ctokOfP {J : Type} {eJ : BitEncoding J} (p : Program J (ℕ × List ℕ) eJ (prodBitEncoding NB LNB)) (t : J → CTok)
    (h : ∀ j, p.run j = (t j).code) : Program J CTok eJ cTokBits :=
  castP cTokBits p t fun j => by rw [h]; rfl

@[simp] theorem ctokOfP_run {J : Type} {eJ : BitEncoding J} (p : Program J (ℕ × List ℕ) eJ (prodBitEncoding NB LNB))
    (t : J → CTok) (h : ∀ j, p.run j = (t j).code) (j : J) : (ctokOfP p t h).run j = t j := rfl

/-- The tag and numbers of a token. -/
def cTokCodeP {J : Type} {eJ : BitEncoding J} (t : Program J CTok eJ cTokBits) :
    Program J (ℕ × List ℕ) eJ (prodBitEncoding NB LNB) :=
  (injOutP (prodBitEncoding NB LNB) CTok.code CTok.code_injective).comp t

@[simp] theorem cTokCodeP_run {J : Type} {eJ : BitEncoding J} (t : Program J CTok eJ cTokBits) (j : J) :
    (cTokCodeP t).run j = (t.run j).code := rfl

/-- The bits of a token with numbers at most `M`. -/
theorem cTok_size_le {M : ℕ} (t : CTok) (h : ∀ y ∈ t.code.2, y ≤ M + 2) (hl : t.code.2.length ≤ 3)
    (ht : t.code.1 ≤ 3) : cTokBits.size t ≤ 40 * (Nat.size M + 1) := by
  rw [cTokBits_size, prodBitEncoding_size]
  have h1 : NB.size t.code.1 ≤ 2 := by
    rw [natBitEncoding_size_eq_natSize]; exact (Nat.size_le_size ht).trans (by decide)
  have h2 := lnb_size_le_bits (l := t.code.2) (Z := Nat.size M + 3) fun y hy => by
    have := natSize_add_le M 2
    have h2s : Nat.size 2 = 2 := by decide
    have := Nat.size_le_size (h y hy)
    have : max (Nat.size M) (Nat.size 2) ≤ Nat.size M + 2 := max_le (by omega) (by omega)
    omega
  have : t.code.2.length * (Nat.size M + 3 + 1) ≤ 3 * (Nat.size M + 4) := Nat.mul_le_mul hl (by omega)
  omega

/-! ## The tokens of a tree -/

/-- An item token of a crossing side. -/
def sideTokP (far : Bool) : Program (ℕ × ℕ × Bool) (List CTok) (prodBitEncoding NB (prodBitEncoding NB BB))
    (listBitEncoding cTokBits) :=
  singleProgram (ctokOfP ((natProgram 0).fanout (numsP [cKey, natProgram (ctokSide (some far)), cNode]))
    (fun f => .item ⟨f.1, some far, f.2.1⟩) fun f => by simp [CTok.code])

/-- **The rules of the tokens of a tree.** -/
def toksRules : ListRules CTok cTokBits where
  pre := sideTokP false
  suf := sideTokP true
  readout := singleProgram (ctokOfP ((natProgram 0).fanout (numsP [rKey, natProgram 0, rNode]))
    (fun f => .item ⟨f.1, none, f.2.2.1⟩) fun f => by simp [CTok.code, ctokSide])
  corner := singleProgram (ctokOfP ((natProgram 1).fanout (numsP [Program.identity NB])) (fun c => .corner c)
    fun c => by simp [CTok.code])
  cX := 40
  pre_len := fun _ => by simp [sideTokP]
  suf_len := fun _ => by simp [sideTokP]
  readout_len := fun _ => by simp
  corner_len := fun _ => by simp
  pre_size := fun M f h1 h2 x hx => by
    simp only [sideTokP, singleProgram_run, List.mem_singleton] at hx; rw [hx]
    exact cTok_size_le (M := M) (.item ⟨f.1, some false, f.2.1⟩) (by simp [CTok.code, ctokSide]; omega) (by simp [CTok.code])
      (by simp [CTok.code])
  suf_size := fun M f h1 h2 x hx => by
    simp only [sideTokP, singleProgram_run, List.mem_singleton] at hx; rw [hx]
    exact cTok_size_le (M := M) (.item ⟨f.1, some true, f.2.1⟩) (by simp [CTok.code, ctokSide]; omega) (by simp [CTok.code])
      (by simp [CTok.code])
  readout_size := fun M f h1 h2 h3 h4 x hx => by
    simp only [singleProgram_run, List.mem_singleton] at hx; rw [hx]
    exact cTok_size_le (M := M) (.item ⟨f.1, none, f.2.2.1⟩) (by simp [CTok.code, ctokSide]; omega) (by simp [CTok.code])
      (by simp [CTok.code])
  corner_size := fun M c h x hx => by
    simp only [singleProgram_run, List.mem_singleton] at hx; rw [hx]
    exact cTok_size_le (M := M) (.corner c) (by simp [CTok.code]; omega) (by simp [CTok.code]) (by simp [CTok.code])

mutual
theorem toksRules_tree : ∀ t : RTree, toksRules.ltree t = t.toks
  | .equality cs => by rw [ListRules.ltree, toksRules_forest cs]; rfl
  | .crossing key p inv c => by
    rw [ListRules.ltree, toksRules_tree c]; simp [RTree.toks, toksRules, sideTokP]
  | .readout key k p d => by simp [ListRules.ltree, RTree.toks, toksRules]
  | .corner c => by simp [ListRules.ltree, RTree.toks, toksRules]

theorem toksRules_forest : ∀ cs : RForest, toksRules.lforest cs = cs.toks
  | .nil => rfl
  | .cons t rest => by rw [ListRules.lforest, toksRules_tree t, toksRules_forest rest]; rfl
end

/-- **The machine of the tokens of a tree.** -/
def ctoksP : Program RTree (List CTok) rtreeBits (listBitEncoding cTokBits) := toksRules.ltreeP

theorem ctoksP_run (t : RTree) : ctoksP.run t = t.toks := by rw [ctoksP, ListRules.ltreeP_run, toksRules_tree]

end SymPlGH.Paper.Section14Record
