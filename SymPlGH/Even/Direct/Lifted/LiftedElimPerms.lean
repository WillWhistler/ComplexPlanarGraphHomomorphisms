module

public import SymPlGH.Even.Direct.Lifted.LiftedElimRotStep
public import SymPlGH.Even.Direct.Lifted.LiftedElimTensor

/-!
# The permutations of the words compose along the elimination

Lemma 14.23, read at the lifts (Lemma 14.34). When the permutations of the two sides of
every expression are those of its input and output letters, under the mate law, a state whose permutations of words
compose (`PermsL`), with no input and with the output of its row (`PermsRowL`), keeps these through a rotation
(`permsL_rotNode`), a tensor product and a cap of its first two ports (`permsL_capNode`). So they hold at every node of
the elimination (`permsRowL_eliminate`) and at the closure of its nodes (`permsL_closeNodes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

section Perms

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] {T : LiftedLetters RT R₀.letters H}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram} {inProgram outP : CExpr R₀.signature → H}
  (e0 : ℕ) (addr : ℕ → ℕ)

variable (inProgram outP ws) in
/-- **A node whose permutations of words compose, with no input and the output of its row.** -/
def PermsRowL (n : List (ℕ × Bool) × CExpr R₀.signature) : Prop :=
  PermsL inProgram outP n.2 ∧ inLen ws n.2 = 0 ∧ outP n.2 = rowPermL outP addr n.1

/-- The permutations compose along a tensor. -/
theorem permsL_tensor (hin : ∀ c, inProgram c = wordPerm T.σ (inLettersC X ws c))
    (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c)) {f g : CExpr R₀.signature} (hf : PermsL inProgram outP f)
    (hg : PermsL inProgram outP g) : PermsL inProgram outP (.tensor f g) :=
  ⟨hf, hg, by rw [hin, hin, hin]; simp only [inLettersC, wordPerm_append],
    by rw [hout, hout, hout]; simp only [outLettersC, wordPerm_append]⟩

/-- The permutations compose along a composite. -/
theorem permsL_comp (hin : ∀ c, inProgram c = wordPerm T.σ (inLettersC X ws c))
    (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c)) {f g : CExpr R₀.signature} (hf : PermsL inProgram outP f)
    (hg : PermsL inProgram outP g) (hfg : inProgram g = outP f) : PermsL inProgram outP (.comp f g) :=
  ⟨hf, hg, by rw [hin, hin]; rfl, by rw [hout, hout]; rfl, hfg⟩

/-- The permutations compose at an atom. -/
theorem permsL_atom (hin : ∀ c, inProgram c = wordPerm T.σ (inLettersC X ws c))
    (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c))
    (hmate : ∀ x : Letter, T.σ (X.letterOf (x.1, !x.2)) = (T.σ (X.letterOf x))⁻¹) {c : CExpr R₀.signature}
    (hc : (∃ q, c = .identity q) ∨ (∃ q, c = .cup q) ∨ ∃ q, c = .cap q) : PermsL inProgram outP c := by
  rcases hc with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨q, rfl⟩ <;>
    exact permsL_of_letters T.σ X ws inProgram outP hin hout hmate _ trivial trivial

/-- The input permutation of an identity row is its row permutation. -/
theorem inProgram_idRow (hin : ∀ c, inProgram c = wordPerm T.σ (inLettersC X ws c))
    (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c)) (he0 : portWordAt ws (e0, false) = []) :
    ∀ row : List (ℕ × Bool), inProgram (idRow e0 addr row) = rowPermL outP addr row
  | [] => by rw [hin]; simp [idRow, inLettersC, he0, rowPermL]
  | q :: row => by
      rw [rowPermL, ← inProgram_idRow hin hout he0 row, hin, hin, portPermL_eq addr hout]
      simp only [idRow, inLettersC, wordPerm_append]

/-- The permutations compose along an identity row. -/
theorem permsL_idRow (hin : ∀ c, inProgram c = wordPerm T.σ (inLettersC X ws c))
    (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c))
    (hmate : ∀ x : Letter, T.σ (X.letterOf (x.1, !x.2)) = (T.σ (X.letterOf x))⁻¹) :
    ∀ row : List (ℕ × Bool), PermsL inProgram outP (idRow (S := R₀.signature) e0 addr row)
  | [] => permsL_atom hin hout hmate (Or.inl ⟨_, rfl⟩)
  | _ :: row => permsL_tensor hin hout (permsL_atom hin hout hmate (Or.inl ⟨_, rfl⟩))
      (permsL_idRow hin hout hmate row)

/-- The input permutation of the identity on a port is its port permutation. -/
theorem inProgram_identity_port (hin : ∀ c, inProgram c = wordPerm T.σ (inLettersC X ws c))
    (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c)) (q : ℕ × Bool) :
    inProgram (.identity (portAt addr q)) = portPermL outP addr q := by
  rw [hin, portPermL, hout]; rfl

/-- **The permutations of the words of a rotated node compose** when they compose in the node, which has no input and
the output of its row. -/
theorem permsL_rotNode (hin : ∀ c, inProgram c = wordPerm T.σ (inLettersC X ws c))
    (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c))
    (hmate : ∀ x : Letter, T.σ (X.letterOf (x.1, !x.2)) = (T.σ (X.letterOf x))⁻¹)
    (he0 : portWordAt ws (e0, false) = []) {p : ℕ × Bool} {row : List (ℕ × Bool)} {c : CExpr R₀.signature}
    (hc : PermsL inProgram outP c) (hc0 : inLen ws c = 0) (hco : outP c = rowPermL outP addr (p :: row)) :
    PermsL inProgram outP (rotNode e0 addr p row c) := by
  have hin1 : inProgram c = 1 := by
    have e := length_inLettersC X ws c
    rw [hc0] at e
    rw [hin, List.eq_nil_of_length_eq_zero e]
    rfl
  have hid : ∀ q, PermsL inProgram outP (CExpr.identity (S := R₀.signature) q) := fun q =>
    permsL_atom hin hout hmate (Or.inl ⟨q, rfl⟩)
  have hidp := inProgram_identity_port (X := X) addr hin hout p
  have hidf := inProgram_identity_port (X := X) addr hin hout (p.1, !p.2)
  have hodp : outP (.identity (portAt addr p)) = portPermL outP addr p := rfl
  have hodf : outP (.identity (portAt addr (p.1, !p.2))) = portPermL outP addr (p.1, !p.2) := rfl
  have hT1 := permsL_tensor hin hout (permsL_tensor hin hout (hid (portAt addr (p.1, !p.2))) hc)
    (hid (portAt addr p))
  have hT2 := permsL_tensor hin hout (permsL_tensor hin hout
    (permsL_atom hin hout hmate (Or.inr (Or.inr ⟨portAt addr p, rfl⟩))) (permsL_idRow e0 addr hin hout hmate row))
    (hid (portAt addr p))
  have hcup := permsL_atom (c := CExpr.cup (portAt addr (p.1, !p.2))) hin hout hmate (Or.inr (Or.inl ⟨_, rfl⟩))
  -- the input of the first tensor product is the output of the cup
  have h1 : inProgram (.tensor (.tensor (.identity (portAt addr (p.1, !p.2))) c) (.identity (portAt addr p))) =
      outP (.cup (portAt addr (p.1, !p.2))) := by
    rw [hT1.2.2.1, hT1.1.2.2.1, hin1, hidp, hidf, one_mul]
    have e := outProgram_cup_port (T := T) (X := X) (ws := ws) (outP := outP) addr hout p
    simp only [portAt] at e ⊢
    rw [e]
  have hA := permsL_comp hin hout hcup hT1 h1
  -- the input of the second tensor product is the output of the first
  have h2 : inProgram (.tensor (.tensor (.cap (portAt addr p)) (idRow e0 addr row)) (.identity (portAt addr p))) =
      outP (.comp (.cup (portAt addr (p.1, !p.2)))
        (.tensor (.tensor (.identity (portAt addr (p.1, !p.2))) c) (.identity (portAt addr p)))) := by
    rw [hA.2.2.2.1, hT2.2.2.1, hT2.1.2.2.1, hT1.2.2.2, hT1.1.2.2.2, hidp, hodp, hodf, hco,
      inProgram_idRow e0 addr hin hout he0 row, inProgram_cap_port addr hin hout p]
    simp only [rowPermL]
    group
  exact permsL_comp hin hout hA hT2 h2

/-- **The permutations of the words of a capped node compose** when they compose in the node, whose output is that of
its row, the two ends of the ribbon first. -/
theorem permsL_capNode (hin : ∀ c, inProgram c = wordPerm T.σ (inLettersC X ws c))
    (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c))
    (hmate : ∀ x : Letter, T.σ (X.letterOf (x.1, !x.2)) = (T.σ (X.letterOf x))⁻¹)
    (he0 : portWordAt ws (e0, false) = []) {p' : ℕ × Bool} {row : List (ℕ × Bool)} {c : CExpr R₀.signature}
    (hc : PermsL inProgram outP c) (hco : outP c = rowPermL outP addr ((p'.1, !p'.2) :: p' :: row)) :
    PermsL inProgram outP (capNode e0 addr p' row c) := by
  have hT := permsL_tensor hin hout (permsL_atom (c := CExpr.cap (portAt addr p')) hin hout hmate
    (Or.inr (Or.inr ⟨_, rfl⟩))) (permsL_idRow e0 addr hin hout hmate row)
  refine permsL_comp hin hout hc hT ?_
  rw [hT.2.2.1, hco, inProgram_idRow e0 addr hin hout he0 row, inProgram_cap_port addr hin hout p']
  simp only [rowPermL]
  group

/-- The output permutation of a capped node is its row permutation. -/
theorem outProgram_capNode (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c))
    (he0 : portWordAt ws (e0, false) = []) (p' : ℕ × Bool) (row : List (ℕ × Bool)) (c : CExpr R₀.signature) :
    outP (capNode e0 addr p' row c) = rowPermL outP addr row := by
  rw [← outProgram_idRow (T := T) (X := X) (ws := ws) e0 addr hout he0 row, hout, hout]
  simp only [capNode, outLettersC, List.nil_append]

variable (T X)
variable (hin : ∀ c, inProgram c = wordPerm T.σ (inLettersC X ws c)) (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c))
  (hmate : ∀ x : Letter, T.σ (X.letterOf (x.1, !x.2)) = (T.σ (X.letterOf x))⁻¹) (he0 : portWordAt ws (e0, false) = [])

include hin hout hmate he0

/-- Iterated rotation keeps the row permutations. -/
theorem permsRowL_rotK : ∀ (k : ℕ) (x : List (ℕ × Bool) × CExpr R₀.signature), PermsRowL ws inProgram outP addr x →
    PermsRowL ws inProgram outP addr (rotK e0 addr k x)
  | 0, _, h => h
  | _ + 1, ([], _), h => h
  | k + 1, (p :: row, c), ⟨hc, hc0, hco⟩ => permsRowL_rotK k _
      ⟨permsL_rotNode e0 addr hin hout hmate he0 hc hc0 hco, rfl,
        by rw [outProgram_rotNode (T := T) (X := X) e0 addr hout he0, rowPermL_append]; simp [rowPermL]⟩

omit hmate he0 in
/-- The tensor keeps the row permutations. -/
theorem permsRowL_tensor {x y : List (ℕ × Bool) × CExpr R₀.signature} (hx : PermsRowL ws inProgram outP addr x)
    (hy : PermsRowL ws inProgram outP addr y) : PermsRowL ws inProgram outP addr (x.1 ++ y.1, .tensor x.2 y.2) :=
  ⟨permsL_tensor hin hout hx.1 hy.1, show inLen ws x.2 + inLen ws y.2 = 0 by rw [hx.2.1, hy.2.1],
    by
      rw [show outP (.tensor x.2 y.2) = outP y.2 * outP x.2 by
        rw [hout, hout, hout]; simp only [outLettersC, wordPerm_append], hx.2.2, hy.2.2, rowPermL_append]⟩

/-- Capping keeps the row permutations. -/
theorem permsRowL_capNode {p' : ℕ × Bool} {row : List (ℕ × Bool)} {c : CExpr R₀.signature}
    (h : PermsRowL ws inProgram outP addr ((p'.1, !p'.2) :: p' :: row, c)) :
    PermsRowL ws inProgram outP addr (row, capNode e0 addr p' row c) :=
  ⟨permsL_capNode e0 addr hin hout hmate he0 h.1 h.2.2, h.2.1, outProgram_capNode (T := T) (X := X) e0 addr hout he0 _ _ _⟩

/-- Fusion keeps the row permutations. -/
theorem permsRowL_fuseNodes {e : ℕ} {b : Bool} {x y : List (ℕ × Bool) × CExpr R₀.signature} (hex : (e, b) ∈ x.1)
    (hey : (e, !b) ∈ y.1) (hx : PermsRowL ws inProgram outP addr x) (hy : PermsRowL ws inProgram outP addr y) :
    PermsRowL ws inProgram outP addr (fuseNodes e0 addr e b x y) := by
  set x' := rotK e0 addr (x.1.idxOf (e, b) + 1) x with hx'
  set y' := rotK e0 addr (y.1.idxOf (e, !b)) y with hy'
  set t := rotK e0 addr (x'.1.length - 1) (x'.1 ++ y'.1, .tensor x'.2 y'.2) with ht
  have it : PermsRowL ws inProgram outP addr t := permsRowL_rotK T X e0 addr hin hout hmate he0 _ _
    (permsRowL_tensor T X addr hin hout (permsRowL_rotK T X e0 addr hin hout hmate he0 _ _ hx)
      (permsRowL_rotK T X e0 addr hin hout hmate he0 _ _ hy))
  have hrow : t.1 = ((e, !b).1, !(e, !b).2) :: (e, !b) :: t.1.drop 2 := by
    rw [ht, rotK_fst, hx', hy', rotK_fst, rotK_fst, fuse_row hex hey, Bool.not_not]
    rfl
  have it' : PermsRowL ws inProgram outP addr (((e, !b).1, !(e, !b).2) :: (e, !b) :: t.1.drop 2, t.2) := by
    rw [← hrow]; exact it
  exact permsRowL_capNode T X e0 addr hin hout hmate he0 it'

/-- Capping a loop keeps the row permutations. -/
theorem permsRowL_capLoop {e : ℕ} {b : Bool} {x : List (ℕ × Bool) × CExpr R₀.signature} {rest : List (ℕ × Bool)}
    (hadj : x.1.rotate (x.1.idxOf (e, b)) = (e, b) :: (e, !b) :: rest) (hx : PermsRowL ws inProgram outP addr x) :
    PermsRowL ws inProgram outP addr (capLoop e0 addr e b x) := by
  set x' := rotK e0 addr (x.1.idxOf (e, b)) x with hx'
  have ix := permsRowL_rotK T X e0 addr hin hout hmate he0 (x.1.idxOf (e, b)) x hx
  have hrow : x'.1 = ((e, !b).1, !(e, !b).2) :: (e, !b) :: x'.1.drop 2 := by
    rw [hx', rotK_fst, hadj, Bool.not_not]
    rfl
  have ix' : PermsRowL ws inProgram outP addr (((e, !b).1, !(e, !b).2) :: (e, !b) :: x'.1.drop 2, x'.2) := by
    rw [← hrow]; exact ix
  exact permsRowL_capNode T X e0 addr hin hout hmate he0 ix'

/-- An elimination step keeps the row permutations. -/
theorem permsRowL_elimStep (nodes : List (List (ℕ × Bool) × CExpr R₀.signature))
    (h : ∀ n ∈ nodes, PermsRowL ws inProgram outP addr n) : ∀ n ∈ elimStep e0 addr nodes, PermsRowL ws inProgram outP addr n := by
  unfold elimStep
  rcases hf : fuseSplit nodes with _ | ⟨p, x, y, rest⟩
  · simp only
    rcases hc : capSplit nodes with _ | ⟨p, x, rest⟩
    · exact h
    · simp only
      obtain ⟨perm, hp, hadj⟩ := capSplit_spec hc
      obtain ⟨R', hR'⟩ := rotate_of_adjacentIn hp hadj
      intro n hn
      rcases List.mem_cons.mp hn with rfl | hn
      · exact permsRowL_capLoop T X e0 addr hin hout hmate he0 hR' (h x (perm.symm.subset List.mem_cons_self))
      · exact h n (perm.symm.subset (List.mem_cons_of_mem _ hn))
  · simp only
    obtain ⟨perm, hp, hq⟩ := fuseSplit_spec hf
    intro n hn
    rcases List.mem_cons.mp hn with rfl | hn
    · exact permsRowL_fuseNodes T X e0 addr hin hout hmate he0 hp hq (h x (perm.symm.subset List.mem_cons_self))
        (h y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact h n (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hn)))

variable (segs : ℕ → List (ℕ × Bool)) (ent : ℕ × Bool → List Bool)

/-- **The permutations of the words compose after rotations of an instrumented node.** -/
theorem permsL_rotKW (k : ℕ) {s : List (ℕ × Bool) × NodeWG R₀.signature R₀}
    (h : PermsRowL ws inProgram outP addr (mapSnd Prod.fst s)) : PermsL inProgram outP (rotKW segs e0 addr k s).2.1 := by
  have e := congrArg Prod.snd (rotKW_map segs e0 addr k s)
  simp only [mapSnd] at e
  rw [e]
  exact (permsRowL_rotK T X e0 addr hin hout hmate he0 k _ h).1

/-- **The permutations of the words compose after a step of the instrumented elimination.** -/
theorem permsL_elimStepW (nodes : List (List (ℕ × Bool) × NodeWG R₀.signature R₀))
    (h : ∀ n ∈ nodes, PermsRowL ws inProgram outP addr (mapSnd Prod.fst n)) :
    ∀ n ∈ elimStepW segs e0 addr ent nodes, PermsL inProgram outP n.2.1 := by
  intro n hn
  have hm : mapSnd Prod.fst n ∈ elimStep e0 addr (nodes.map (mapSnd Prod.fst)) := by
    rw [← elimStepW_map segs e0 addr ent nodes]
    exact List.mem_map_of_mem hn
  refine (permsRowL_elimStep T X e0 addr hin hout hmate he0 _ (fun m hm' => ?_) _ hm).1
  obtain ⟨n0, hn0, rfl⟩ := List.mem_map.mp hm'
  exact h n0 hn0

end Perms

end SymPlGH.Record.Direct
