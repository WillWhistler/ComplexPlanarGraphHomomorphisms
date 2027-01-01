module

public import SymPlGH.Paper.Section14RecordPlusExpand
public import SymPlGH.Paper.Section14RecordStepInterface

/-!
# The positions of the table (Lemma 14.34)

The positions of the table of the expansion `D⁺` are one for each run and one for each leaf and each number of the
family (`PlusData.width_sum`). The counts of the pieces of the expansion:

* every local tensor of the expansion is a leaf; a fixed tensor gives one, the map `β` of a string at most two (the
  inclusion and its adjoint), and the map `φ_ψ` of a detached tree `t` at most `2 + 2 t.nodes` (the inclusion, the
  equality tensor of one leg, and the equality tensors and readouts of the tree);
* each node of the expressions is used at most once, by a later node, so the leaves of the content are at most the sum
  of these counts over the nodes (`Record.leaves_plusAt_le`), at most `2 + 16 |G|` for each node
  (`Record.plusWithG_leaves`);
* a reader stands on a leg of a local tensor, and a local tensor has at most `P.arity` legs, the largest number of legs
  of a coupon of the datum; the transports at a rotation add two reads for each port of the transported string and no
  leaf (`PlusCatalogue.rotReads`), so a node adds at most `P.arity + 1` runs for each of its local tensors and these
  reads (`PlusCatalogue.nodePlus_counts`, `Record.plusRunsAt_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner
open scoped BigOperators

variable {P : PlusData}

/-! ## The count of the positions -/

namespace PlusData

theorem sum_range_kinds {α : Type} (N : ℕ) : ∀ l : List (Option α),
    (∑ j ∈ Finset.range l.length, if (l.getD j none).isSome then 1 else N) =
      (l.filter Option.isSome).length + (l.filter Option.isNone).length * N
  | [] => by simp
  | a :: l => by
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      rw [sum_range_kinds N l]
      cases a <;> simp <;> ring

/-- **The number of positions**: one for each run and one for each leaf and each number of the family. -/
theorem width_sum (P : PlusData) (ws : WordProgram) (c : CExpr P.R.signature)
    {E : Σ u v, SymPlGH.Evaluation.Odd.Record.Expr P.R.signature u v} {ps : List ℕ}
    (h : CExpr.expandVars P.X ws c = some (E, ps)) :
    (∑ j : Fin ps.length, P.width c j) = P.runs c + P.leaves c * P.numbers := by
  have hlen := CExpr.length_varKinds P.X ws c h
  rw [Fin.sum_univ_eq_sum_range (fun j => P.width c j), ← hlen]
  simp only [width, kindAt]
  exact sum_range_kinds P.numbers _

@[simp] theorem leaves_comp (f g : CExpr P.R.signature) : P.leaves (.comp f g) = P.leaves f + P.leaves g := by
  simp [leaves, CExpr.varKinds, List.filter_append]
@[simp] theorem leaves_tensor (f g : CExpr P.R.signature) : P.leaves (.tensor f g) = P.leaves f + P.leaves g := by
  simp [leaves, CExpr.varKinds, List.filter_append]
@[simp] theorem runs_comp (f g : CExpr P.R.signature) : P.runs (.comp f g) = P.runs f + P.runs g := by
  simp [runs, CExpr.varKinds, List.filter_append]
@[simp] theorem runs_tensor (f g : CExpr P.R.signature) : P.runs (.tensor f g) = P.runs f + P.runs g := by
  simp [runs, CExpr.varKinds, List.filter_append]
@[simp] theorem leaves_occ (k : Fin P.R.signature.coupons) : P.leaves (.occ k) = 1 := rfl
@[simp] theorem runs_occ (k : Fin P.R.signature.coupons) : P.runs (.occ k) = 0 := rfl
@[simp] theorem leaves_read (a : Fin P.R.letters) : P.leaves (.read a) = 0 := rfl
@[simp] theorem runs_read (a : Fin P.R.letters) : P.runs (.read a) = 1 := rfl
@[simp] theorem leaves_identity (p : ℕ × Bool) : P.leaves (.identity p) = 0 := rfl
@[simp] theorem runs_identity (p : ℕ × Bool) : P.runs (.identity p) = 0 := rfl
@[simp] theorem leaves_cup (p : ℕ × Bool) : P.leaves (.cup p) = 0 := rfl
@[simp] theorem runs_cup (p : ℕ × Bool) : P.runs (.cup p) = 0 := rfl
@[simp] theorem leaves_cap (p : ℕ × Bool) : P.leaves (.cap p) = 0 := rfl
@[simp] theorem runs_cap (p : ℕ × Bool) : P.runs (.cap p) = 0 := rfl
@[simp] theorem leaves_select (ls : List (Fin P.R.letters)) : P.leaves (.select ls) = 0 := by
  simp [leaves, CExpr.varKinds, List.filter_map]
@[simp] theorem runs_select (ls : List (Fin P.R.letters)) : P.runs (.select ls) = ls.length := by
  simp [runs, CExpr.varKinds, List.filter_map]
@[simp] theorem leaves_table (l : ℕ) (a b : ℕ × Bool) : P.leaves (.table l a b) = 0 := rfl
@[simp] theorem runs_table (l : ℕ) (a b : ℕ × Bool) : P.runs (.table l a b) = 0 := rfl

/-- **The largest number of legs of a coupon of the datum.** -/
def arity (P : PlusData) : ℕ :=
  Finset.univ.sup fun k : Fin P.R.signature.coupons => (P.R.signature.input k).length + (P.R.signature.output k).length

theorem le_arity (k : Fin P.R.signature.coupons) :
    (P.R.signature.input k).length + (P.R.signature.output k).length ≤ P.arity :=
  Finset.le_sup (f := fun k : Fin P.R.signature.coupons =>
    (P.R.signature.input k).length + (P.R.signature.output k).length) (Finset.mem_univ k)

end PlusData

open PlusData

/-- An expression with no variables: neither leaves nor runs. -/
def NoVars (c : CExpr P.R.signature) : Prop := P.leaves c = 0 ∧ P.runs c = 0

/-- **Few runs**: at most `A` runs for each leaf. -/
def FewRuns (A : ℕ) (c : CExpr P.R.signature) : Prop := P.runs c ≤ A * P.leaves c

namespace PlusCatalogue

variable (Cat : PlusCatalogue P) (ws : WordProgram)

theorem noVars_comp {f g : CExpr P.R.signature} (hf : NoVars f) (hg : NoVars g) : NoVars (.comp f g) := by
  unfold NoVars at *; simp only [leaves_comp, runs_comp]; omega
theorem noVars_tensor {f g : CExpr P.R.signature} (hf : NoVars f) (hg : NoVars g) : NoVars (.tensor f g) := by
  unfold NoVars at *; simp only [leaves_tensor, runs_tensor]; omega
theorem noVars_identity (p : ℕ × Bool) : NoVars (P := P) (.identity p) := ⟨rfl, rfl⟩
theorem noVars_cup (p : ℕ × Bool) : NoVars (P := P) (.cup p) := ⟨rfl, rfl⟩
theorem noVars_cap (p : ℕ × Bool) : NoVars (P := P) (.cap p) := ⟨rfl, rfl⟩
theorem noVars_table (l : ℕ) (a b : ℕ × Bool) : NoVars (P := P) (.table l a b) := ⟨rfl, rfl⟩

theorem noVars_idPorts (ps : List (ℕ × Bool)) : NoVars (Cat.idPorts ws ps) := by
  induction ps with
  | nil => exact noVars_identity _
  | cons p ps ih => cases ps with
    | nil => exact noVars_identity _
    | cons q qs => exact noVars_tensor (noVars_identity _) ih

theorem noVars_cupPorts (ps : List (ℕ × Bool)) : NoVars (Cat.cupPorts ws ps) := by
  induction ps with
  | nil => exact noVars_identity _
  | cons p ps ih => cases ps with
    | nil => exact noVars_cup _
    | cons q qs =>
        exact noVars_comp (noVars_cup _) (noVars_tensor (noVars_identity _) (noVars_tensor ih (noVars_identity _)))

theorem noVars_capPorts (ps : List (ℕ × Bool)) : NoVars (Cat.capPorts ws ps) := by
  induction ps with
  | nil => exact noVars_identity _
  | cons p ps ih => cases ps with
    | nil => exact noVars_cap _
    | cons q qs =>
        exact noVars_comp
          (noVars_tensor (Cat.noVars_idPorts ws _) (noVars_tensor (noVars_cap _) (Cat.noVars_idPorts ws _))) ih

theorem noVars_crossP (s c : Bool) (p : ℕ × Bool) : NoVars (Cat.crossProgram ws s c p) := noVars_table _ _ _

theorem noVars_crossPinv (s c : Bool) (p : ℕ × Bool) : NoVars (Cat.crossPinv ws s c p) :=
  noVars_comp (noVars_tensor (noVars_cup _) (noVars_tensor (noVars_identity _) (noVars_identity _)))
    (noVars_comp (noVars_tensor (noVars_identity _) (noVars_tensor (Cat.noVars_crossP ws _ _ _) (noVars_identity _)))
      (noVars_tensor (noVars_identity _) (noVars_tensor (noVars_identity _) (noVars_cap _))))

theorem noVars_crossLeft1 (s c : Bool) (p : ℕ × Bool) : NoVars (Cat.crossLeft1 ws s c p) := Cat.noVars_crossP ws _ _ _

theorem noVars_crossRight1 (s c : Bool) (p : ℕ × Bool) : NoVars (Cat.crossRight1 ws s c p) :=
  Cat.noVars_crossPinv ws _ _ _

theorem noVars_crossLeftRev (s c : Bool) (ps : List (ℕ × Bool)) : NoVars (Cat.crossLeftRev ws s c ps) := by
  induction ps with
  | nil => exact noVars_identity _
  | cons q rest ih =>
      exact noVars_comp (noVars_tensor (Cat.noVars_idPorts ws _) (Cat.noVars_crossLeft1 ws _ _ _))
        (noVars_tensor ih (noVars_identity _))

theorem noVars_crossLeft (s c : Bool) (ps : List (ℕ × Bool)) : NoVars (Cat.crossLeft ws s c ps) :=
  Cat.noVars_crossLeftRev ws s c _

theorem noVars_crossRight (s c : Bool) (ps : List (ℕ × Bool)) : NoVars (Cat.crossRight ws s c ps) := by
  induction ps with
  | nil => exact noVars_identity _
  | cons p ps ih =>
      exact noVars_comp (noVars_tensor (Cat.noVars_crossRight1 ws _ _ _) (Cat.noVars_idPorts ws _))
        (noVars_tensor (noVars_identity _) ih)

@[simp] theorem leaves_idPorts (ps : List (ℕ × Bool)) : P.leaves (Cat.idPorts ws ps) = 0 := (Cat.noVars_idPorts ws ps).1
@[simp] theorem runs_idPorts (ps : List (ℕ × Bool)) : P.runs (Cat.idPorts ws ps) = 0 := (Cat.noVars_idPorts ws ps).2
@[simp] theorem leaves_cupPorts (ps : List (ℕ × Bool)) : P.leaves (Cat.cupPorts ws ps) = 0 :=
  (Cat.noVars_cupPorts ws ps).1
@[simp] theorem runs_cupPorts (ps : List (ℕ × Bool)) : P.runs (Cat.cupPorts ws ps) = 0 := (Cat.noVars_cupPorts ws ps).2
@[simp] theorem leaves_capPorts (ps : List (ℕ × Bool)) : P.leaves (Cat.capPorts ws ps) = 0 :=
  (Cat.noVars_capPorts ws ps).1
@[simp] theorem runs_capPorts (ps : List (ℕ × Bool)) : P.runs (Cat.capPorts ws ps) = 0 := (Cat.noVars_capPorts ws ps).2
@[simp] theorem leaves_crossLeft (s c : Bool) (ps : List (ℕ × Bool)) : P.leaves (Cat.crossLeft ws s c ps) = 0 :=
  (Cat.noVars_crossLeft ws s c ps).1
@[simp] theorem runs_crossLeft (s c : Bool) (ps : List (ℕ × Bool)) : P.runs (Cat.crossLeft ws s c ps) = 0 :=
  (Cat.noVars_crossLeft ws s c ps).2
@[simp] theorem leaves_crossRight (s c : Bool) (ps : List (ℕ × Bool)) : P.leaves (Cat.crossRight ws s c ps) = 0 :=
  (Cat.noVars_crossRight ws s c ps).1
@[simp] theorem runs_crossRight (s c : Bool) (ps : List (ℕ × Bool)) : P.runs (Cat.crossRight ws s c ps) = 0 :=
  (Cat.noVars_crossRight ws s c ps).2

theorem counts_transB (a : ℕ × Bool) (M : ℕ) : P.leaves (Cat.transB ws a M) = 0 ∧ P.runs (Cat.transB ws a M) = 1 := by
  simp [transB]

theorem counts_transF : ∀ (L : List (ℕ × Bool)) (M : ℕ),
    P.leaves (Cat.transF ws L M) = 0 ∧ P.runs (Cat.transF ws L M) = L.length
  | [], _ => ⟨rfl, rfl⟩
  | [a], M => Cat.counts_transB ws a M
  | a :: b :: L, M => by
      have h1 := counts_transF (b :: L) M
      have h2 := Cat.counts_transB ws a (Cat.trF ws (b :: L) M)
      show P.leaves (.comp (.tensor (.identity a) (Cat.transF ws (b :: L) M))
          (.tensor (Cat.transB ws a (Cat.trF ws (b :: L) M)) (Cat.idPorts ws (b :: L)))) = 0 ∧
        P.runs (.comp (.tensor (.identity a) (Cat.transF ws (b :: L) M))
          (.tensor (Cat.transB ws a (Cat.trF ws (b :: L) M)) (Cat.idPorts ws (b :: L)))) = (a :: b :: L).length
      simp only [PlusData.leaves_comp, PlusData.leaves_tensor, PlusData.runs_comp, PlusData.runs_tensor,
        PlusData.leaves_identity, PlusData.runs_identity, leaves_idPorts, runs_idPorts, h1.1, h1.2, h2.1, h2.2]
      exact ⟨trivial, by simp⟩

/-- **The side of a rotation**: no more leaves than the given expression, and at most one run more for each port
of `D`. -/
theorem counts_sideE (D : List (ℕ × Bool)) (ok : Bool) (wires tgtWires : List Item) (x : CExpr P.R.signature) :
    P.leaves (Cat.sideE ws D ok wires tgtWires x) ≤ P.leaves x ∧
      P.runs (Cat.sideE ws D ok wires tgtWires x) ≤ P.runs x + D.length := by
  have hF := Cat.counts_transF ws D
  have hFd := Cat.counts_transF ws (dualPorts D)
  have hl : (dualPorts D).length = D.length := by simp [dualPorts]
  unfold sideE
  split
  · unfold sideCore
    split
    · simp
    · split
      · split
        · simp [(hF _).1, (hF _).2]
        · exact ⟨le_rfl, Nat.le_add_right _ _⟩
      · split
        · simp [(hFd _).1, (hFd _).2, hl]
        · exact ⟨le_rfl, Nat.le_add_right _ _⟩
      · exact ⟨le_rfl, Nat.le_add_right _ _⟩
    · exact ⟨le_rfl, Nat.le_add_right _ _⟩
  · exact ⟨le_rfl, Nat.le_add_right _ _⟩

/-- The counts of the pieces of an expansion. -/
local macro "counts" : tactic => `(tactic| simp only [PlusData.leaves_comp, PlusData.leaves_tensor,
  PlusData.runs_comp, PlusData.runs_tensor, PlusData.leaves_occ, PlusData.runs_occ, PlusData.leaves_read,
  PlusData.runs_read, PlusData.leaves_identity, PlusData.runs_identity, PlusData.leaves_cup, PlusData.runs_cup,
  PlusData.leaves_cap, PlusData.runs_cap, PlusData.leaves_table, PlusData.runs_table, PlusData.leaves_select, PlusData.runs_select, leaves_idPorts, runs_idPorts,
  leaves_cupPorts, runs_cupPorts, leaves_capPorts, runs_capPorts, leaves_crossLeft, runs_crossLeft,
  leaves_crossRight, runs_crossRight, Nat.zero_add, Nat.add_zero, Nat.mul_add, Nat.mul_zero, Nat.mul_one,
  Bool.false_eq_true, ↓reduceIte] at *)

/-! ## The local tensors -/

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- **Legs of readers or identities**: no leaf, at most one run. -/
def ReaderLegs : Prop := ∀ i j o a, P.leaves (leg i j o a) = 0 ∧ P.runs (leg i j o a) ≤ 1

variable {leg}

theorem readsAt_counts (lg : ℕ → Letter → CExpr P.R.signature)
    (hlg : ∀ o a, P.leaves (lg o a) = 0 ∧ P.runs (lg o a) ≤ 1) :
    ∀ (offset : ℕ) (w : Word), P.leaves (Cat.readsAt ws lg offset w) = 0 ∧
      P.runs (Cat.readsAt ws lg offset w) ≤ w.length
  | _, [] => ⟨rfl, Nat.zero_le _⟩
  | offset, a :: rest => by
      have h1 := hlg offset a
      have h2 := readsAt_counts lg hlg (offset + 1) rest
      simp only [readsAt, leaves_tensor, runs_tensor, List.length_cons]
      omega

theorem occAt_counts (hleg : ReaderLegs leg) (i j : ℕ) (k : Option (Fin P.R.signature.coupons)) (u v : Word)
    (hk : ∀ k', k = some k' → u.length + v.length ≤ P.arity) :
    ∀ c, Cat.occAt ws leg i j k u v = some c → P.leaves c = 1 ∧ P.runs c ≤ P.arity := by
  intro c h
  cases k with
  | none => cases h
  | some k =>
      simp only [occAt, Option.map_some, Option.some.injEq] at h
      subst h
      have h1 := Cat.readsAt_counts ws (leg i j) (hleg i j) 0 u
      have h2 := Cat.readsAt_counts ws (leg i j) (hleg i j) u.length v
      have h3 := hk k rfl
      simp only [wrapOcc, leaves_comp, runs_comp, leaves_occ, runs_occ]
      omega

theorem occSelAt_counts (hleg : ReaderLegs leg) (i j : ℕ) (k : Option (Fin P.R.signature.coupons)) (u v : Word)
    (hk : ∀ k', k = some k' → u.length + v.length ≤ P.arity) :
    ∀ c, Cat.occSelAt ws leg i j k u v = some c → P.leaves c = 1 ∧ P.runs c ≤ P.arity :=
  Cat.occAt_counts ws hleg i j k u v hk

theorem fewRuns_of_counts {c : CExpr P.R.signature} (h : P.leaves c = 1 ∧ P.runs c ≤ P.arity) :
    FewRuns P.arity c := by
  unfold FewRuns; rw [h.1, Nat.mul_one]; exact h.2

theorem arity_of_words {k : Fin P.R.signature.coupons} {u v : Word}
    (hu : (P.R.signature.input k).length = u.length) (hv : (P.R.signature.output k).length = v.length) :
    u.length + v.length ≤ P.arity := by
  rw [← hu, ← hv]; exact le_arity k

/-! ## Detached trees -/

variable (hleg : ReaderLegs leg)
include hleg

theorem readoutMap_counts (i : ℕ) (s : Bool) (k : ℕ) :
    ∀ (d p j : ℕ) (c : CExpr P.R.signature), Cat.readoutMap ws leg i s k d p j = some c →
      P.leaves c = 1 ∧ P.runs c ≤ P.arity
  | 0, _, j, c, h => by
      refine Cat.occSelAt_counts ws hleg i j _ _ _ ?_ c h
      intro k' hk'
      obtain ⟨hu, hv⟩ := Cat.readout_words s k k' hk'
      exact arity_of_words (by rw [hu]; simp [colourLetter]) (by rw [hv]; simp)
  | d + 1, p, j, c, h => by
      simp only [readoutMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨xz, _, inner, hin, rfl⟩ := h
      have hi := readoutMap_counts i s k d _ j inner hin
      counts
      exact hi

mutual
theorem treeMap_counts (i : ℕ) (s : Bool) :
    ∀ (t : RTree) (j : ℕ) (c : CExpr P.R.signature × ℕ), Cat.treeMap ws leg i s t j = some c →
      P.leaves c.1 + 1 ≤ 2 * t.nodes ∧ FewRuns P.arity c.1
  | .equality cs, j, c, h => by
      simp only [treeMap] at h
      have := forestMap_counts i s cs j c h
      simp only [RTree.nodes]
      exact ⟨by omega, this.2⟩
  | .crossing _ p inv ch, j, c, h => by
      simp only [treeMap, Option.map_eq_some_iff] at h
      obtain ⟨cj, hcj, rfl⟩ := h
      obtain ⟨h1, h2⟩ := treeMap_counts i s ch j cj hcj
      unfold FewRuns at h2 ⊢
      simp only [RTree.nodes]
      cases inv <;> (counts; exact ⟨by omega, h2⟩)
  | .readout _ k p d, j, c, h => by
      simp only [treeMap, Option.map_eq_some_iff] at h
      obtain ⟨e, he, rfl⟩ := h
      have := Cat.readoutMap_counts ws hleg i s k d p j e he
      simp only [RTree.nodes]
      exact ⟨by omega, fewRuns_of_counts this⟩
  | .corner _, j, c, h => by simp [treeMap] at h

theorem forestMap_counts (i : ℕ) (s : Bool) :
    ∀ (f : RForest) (j : ℕ) (c : CExpr P.R.signature × ℕ), Cat.forestMap ws leg i s f j = some c →
      P.leaves c.1 + 1 ≤ 2 * f.nodes ∧ FewRuns P.arity c.1
  | .nil, j, c, h => by simp [forestMap] at h
  | .cons t .nil, j, c, h => by
      simp only [forestMap] at h
      have := treeMap_counts i s t j c h
      simp only [RForest.nodes]
      exact ⟨by omega, this.2⟩
  | .cons t (.cons t' rest), j, c, h => by
      simp only [forestMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨dup, hdup, tj, htj, rj, hrj, rfl⟩ := h
      obtain ⟨hd1, hd2⟩ := Cat.occAt_counts ws hleg i j _ _ _ (fun k' hk' => by
        obtain ⟨hu, hv⟩ := Cat.eqDup_words s k' hk'
        exact arity_of_words (by rw [hu]; simp [colourLetter]) (by rw [hv]; simp [colourLetter])) dup hdup
      obtain ⟨ht1, ht2⟩ := treeMap_counts i s t (j + 1) tj htj
      obtain ⟨hr1, hr2⟩ := forestMap_counts i s (.cons t' rest) tj.2 rj hrj
      unfold FewRuns at ht2 hr2 ⊢
      simp only [RForest.nodes] at hr1 ⊢
      simp only [PlusData.leaves_comp, PlusData.leaves_tensor, PlusData.runs_comp, PlusData.runs_tensor, Nat.mul_add,
        hd1, Nat.mul_one]
      exact ⟨by omega, by omega⟩
end

omit hleg in
/-- **The local tensors of a node**: one for a fixed tensor, two for the map `β` of a string, `2 + 2 t.nodes` for
the map `φ_ψ` of a detached tree `t`, none for the other nodes. -/
def localLeaves : ENode → ℕ
  | .fixed _ _ _ => 1
  | .fixedMap _ _ _ => 1
  | .transport _ _ _ => 2
  | .detached t _ => 2 + 2 * t.nodes
  | _ => 0

omit hleg in
/-- The leaves of the expansion of a node of the environment (`0` where it has none). -/
def envLeaves (env : ℕ → Option (CExpr P.R.signature)) (j : ℕ) : ℕ :=
  match env j with
  | some x => P.leaves x
  | none => 0

omit hleg in
theorem envLeaves_some {env : ℕ → Option (CExpr P.R.signature)} {j : ℕ} {x : CExpr P.R.signature}
    (h : env j = some x) : envLeaves env j = P.leaves x := by
  simp [envLeaves, h]

omit hleg in
/-- The runs of the expansion of a node of the environment (`0` where it has none). -/
def envRuns (env : ℕ → Option (CExpr P.R.signature)) (j : ℕ) : ℕ :=
  match env j with
  | some x => P.runs x
  | none => 0

omit hleg in
theorem envRuns_some {env : ℕ → Option (CExpr P.R.signature)} {j : ℕ} {x : CExpr P.R.signature}
    (h : env j = some x) : envRuns env j = P.runs x := by
  simp [envRuns, h]

variable (K : RecordKit)

omit hleg in
/-- **The reads of the transports at a rotation**: two for each port of the transported string `D`, the first
letters of the target of the map. -/
def rotReads (legs : ℕ → Option (List Item × List Item)) : ENode → ℕ
  | .rotMap _ _ j k =>
      match (legs j).bind fun lJ => splitItems ws k lJ.2 with
      | some cJ => 2 * (Cat.ports ws cJ.1).length
      | none => 0
  | _ => 0

/-- The references, local counts and environment counts of a node, written out. -/
local macro "refsums" : tactic => `(tactic| simp only [ENode.refs, List.map_cons, List.map_nil, List.sum_cons,
  List.sum_nil, localLeaves, rotReads, Nat.zero_add, Nat.add_zero])

/-- **The leaves and runs of the expansion of one node**: at most its local tensors and the leaves of the nodes that it
uses; at most `P.arity + 1` runs for each of its local tensors, two for each port of the string transported at a
rotation, and the runs of the nodes that it uses. -/
theorem nodePlus_counts (legs : ℕ → Option (List Item × List Item)) (env : ℕ → Option (CExpr P.R.signature))
    (i : ℕ) :
    ∀ (e : ENode) (c : CExpr P.R.signature), Cat.nodePlus ws leg K legs env i e = some c →
      P.leaves c ≤ localLeaves e + (e.refs.map (envLeaves env)).sum ∧
        P.runs c ≤ (P.arity + 1) * localLeaves e + Cat.rotReads ws legs e + (e.refs.map (envRuns env)).sum := by
  intro e c h
  cases e with
  | fixed t s g =>
      have := Cat.occSelAt_counts ws hleg i 0 _ _ _ (fun k' hk' => by
        obtain ⟨hu, hv⟩ := Cat.fixed_words _ _ _ k' hk'
        exact arity_of_words (by rw [hu]; simp [flatW]) (by rw [hv]; simp [flatW])) c h
      obtain ⟨h1, h2⟩ := this
      refine ⟨by refsums; omega, ?_⟩
      refsums
      nlinarith
  | fixedMap t s g =>
      have := Cat.occSelAt_counts ws hleg i 0 _ _ _ (fun k' hk' => by
        obtain ⟨hu, hv⟩ := Cat.fixed_words _ _ _ k' hk'
        exact arity_of_words (by rw [hu]; simp [flatW]) (by rw [hv]; simp [flatW])) c h
      obtain ⟨h1, h2⟩ := this
      refine ⟨by refsums; omega, ?_⟩
      refsums
      nlinarith
  | cup p =>
      simp only [nodePlus, Option.some.injEq] at h
      subst h; counts; refsums; omega
  | ident p =>
      simp only [nodePlus, Option.some.injEq] at h
      subst h; counts; refsums; omega
  | rotMap tR tL j k =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨xR, hxR, xL, hxL, xJ, hxJ, lR, _, lL, _, lJ, hlJ, cJ, hcJ, cR, _, cL, _, cLt, _, cRt, _, rfl⟩ := h
      have sL := Cat.counts_sideE ws (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) cL.1 cLt.2 xL
      have sR := Cat.counts_sideE ws (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) cR.1 cRt.2 xR
      have hl : (dualPorts (Cat.ports ws cJ.1)).length = (Cat.ports ws cJ.1).length := by simp [dualPorts]
      have hrot : Cat.rotReads ws legs (.rotMap tR tL j k) = 2 * (Cat.ports ws cJ.1).length := by
        simp only [rotReads, hlJ, Option.bind_some, hcJ]
      rw [hrot]
      counts; refsums
      rw [envLeaves_some hxR, envLeaves_some hxL, envLeaves_some hxJ, envRuns_some hxR, envRuns_some hxL,
        envRuns_some hxJ]
      exact ⟨by omega, by omega⟩
  | juxt a b =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      counts; refsums
      rw [envLeaves_some hx, envLeaves_some hy, envRuns_some hx, envRuns_some hy]
      exact ⟨by omega, by omega⟩
  | mtensor a b =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      counts; refsums
      rw [envLeaves_some hx, envLeaves_some hy, envRuns_some hx, envRuns_some hy]
      exact ⟨by omega, by omega⟩
  | apply m a =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      counts; refsums
      rw [envLeaves_some hx, envLeaves_some hy, envRuns_some hx, envRuns_some hy]
      exact ⟨by omega, by omega⟩
  | mcomp a b =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      counts; refsums
      rw [envLeaves_some hx, envLeaves_some hy, envRuns_some hx, envRuns_some hy]
      exact ⟨by omega, by omega⟩
  | scalar _ a =>
      simp only [nodePlus] at h
      refsums
      rw [envLeaves_some h, envRuns_some h]
      counts
      exact ⟨le_rfl, le_rfl⟩
  | placeCup p a n =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, _, cc, _, rfl⟩ := h
      counts; refsums
      rw [envLeaves_some hx, envRuns_some hx]
      exact ⟨by omega, by omega⟩
  | rotate a n =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, _, cc, _, rfl⟩ := h
      counts; refsums
      rw [envLeaves_some hx, envRuns_some hx]
      exact ⟨by omega, by omega⟩
  | close a n p =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, _, cc, _, dd, _, rfl⟩ := h
      counts; refsums
      rw [envLeaves_some hx, envRuns_some hx]
      exact ⟨by omega, by omega⟩
  | bend a n =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, _, cc, _, rfl⟩ := h
      counts; refsums
      rw [envLeaves_some hx, envRuns_some hx]
      exact ⟨by omega, by omega⟩
  | transport p w inv =>
      simp only [nodePlus] at h
      have hz : P.leaves c = 0 ∧ P.runs c ≤ 1 := by
        repeat' split at h
        all_goals first
          | (cases h; constructor <;> simp)
          | cases h
      obtain ⟨hz1, hz2⟩ := hz
      refsums
      constructor
      · omega
      · nlinarith
  | detached t w =>
      simp only [nodePlus] at h
      split at h
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨incl, hincl, one, hone, tm, htm, two, htwo, l, _, rfl⟩ := h
        obtain ⟨gi1, gi2⟩ := Cat.occAt_counts ws hleg i 0 _ _ _ (fun k' hk' => by
          obtain ⟨hu, hv⟩ := Cat.inclusion_words _ _ k' hk'
          exact arity_of_words (by rw [hu]; simp) (by rw [hv]; simp)) incl hincl
        obtain ⟨go1, go2⟩ := Cat.occAt_counts ws hleg i 1 _ _ _ (fun k' hk' => by
          obtain ⟨hu, hv⟩ := Cat.eqOne_words _ k' hk'
          exact arity_of_words (by rw [hu]; simp) (by rw [hv]; simp [colourLetter])) one hone
        obtain ⟨gt1, gt2⟩ := Cat.treeMap_counts ws hleg i _ t 2 tm htm
        obtain ⟨gw1, gw2⟩ := Cat.occAt_counts ws hleg i _ _ _ _ (fun k' hk' => by
          obtain ⟨hu, hv⟩ := Cat.eqTwo_words _ k' hk'
          exact arity_of_words (by rw [hu]; simp [colourLetter]) (by rw [hv]; simp)) two htwo
        unfold FewRuns at gt2
        counts; refsums
        rw [gi1, go1, gw1]
        refine ⟨by omega, ?_⟩
        nlinarith
      · cases h

/-! ## The nodes of the expressions -/

omit hleg in
theorem length_plusFrom (legs : ℕ → Option (List Item × List Item)) :
    ∀ (i : ℕ) (acc : List (Option (CExpr P.R.signature))) (es : List ENode),
      (Cat.plusFrom ws leg K legs i acc es).length = acc.length + es.length
  | _, acc, [] => by simp [plusFrom]
  | i, acc, e :: rest => by
      simp only [plusFrom]
      rw [length_plusFrom legs (i + 1) _ rest]
      simp; omega

omit hleg in
theorem getD_append_of_lt {α : Type} {l : List (Option α)} (l' : List (Option α)) (k : ℕ) (hk : k < l.length) :
    (l ++ l').getD k none = l.getD k none := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hk, List.getElem_append_left hk]

omit hleg in
theorem plusFrom_spec (legs : ℕ → Option (List Item × List Item)) :
    ∀ (es : List ENode) (acc : List (Option (CExpr P.R.signature))),
      (∀ k < acc.length, (Cat.plusFrom ws leg K legs acc.length acc es).getD k none = acc.getD k none) ∧
      ∀ (j : ℕ) (hj : j < es.length),
        (Cat.plusFrom ws leg K legs acc.length acc es).getD (acc.length + j) none =
          Cat.nodePlus ws leg K legs
            (fun k => if k < acc.length + j then (Cat.plusFrom ws leg K legs acc.length acc es).getD k none
              else none) (acc.length + j) es[j]
  | [], acc => ⟨fun _ _ => rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | e :: rest, acc => by
      have hlen : (acc ++ [Cat.nodePlus ws leg K legs (fun j => acc.getD j none) acc.length e]).length =
          acc.length + 1 := by simp
      have ih := plusFrom_spec legs rest (acc ++ [Cat.nodePlus ws leg K legs (fun j => acc.getD j none) acc.length e])
      rw [hlen] at ih
      have hpre : ∀ k < acc.length + 1, (Cat.plusFrom ws leg K legs acc.length acc (e :: rest)).getD k none =
          (acc ++ [Cat.nodePlus ws leg K legs (fun j => acc.getD j none) acc.length e]).getD k none := by
        intro k hk
        simp only [plusFrom]
        exact ih.1 k hk
      refine ⟨fun k hk => ?_, fun j hj => ?_⟩
      · rw [hpre k (by omega), getD_append_of_lt _ _ hk]
      · rcases j with _ | j
        · rw [Nat.add_zero, hpre _ (by omega), List.getD_eq_getElem _ _ (by simp),
            List.getElem_append_right (by simp)]
          simp only [Nat.sub_self, List.getElem_cons_zero]
          congr 1
          funext k
          split
          · rename_i hk
            rw [hpre k (by omega), getD_append_of_lt _ _ (by omega)]
          · rename_i hk
            exact List.getD_eq_default _ _ (by omega)
        · have := ih.2 j (by simp at hj; omega)
          simp only [plusFrom]
          rw [show acc.length + (j + 1) = acc.length + 1 + j by omega, this]
          rfl

end PlusCatalogue

open PlusCatalogue

namespace Record

variable (Cat : PlusCatalogue P) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit) (r : Record)

/-- The leaves of the expansion of the node at an address (`0` where it has none). -/
def plusLeavesAt (i : ℕ) : ℕ :=
  envLeaves (fun k => (Cat.plusFrom r.program leg K (r.exprLegs K) 0 [] r.exprs).getD k none) i

/-- The local tensors of the node at an address. -/
def localAt (i : ℕ) : ℕ := localLeaves (r.exprs.getD i (.cup 0))

variable {Cat leg K r}

theorem plusLeavesAt_le (hleg : PlusCatalogue.ReaderLegs leg) (hback : r.ExprsBackward) (j : ℕ)
    (hj : j < r.exprs.length) :
    plusLeavesAt Cat leg K r j ≤ r.localAt j + ((r.exprs[j]).refs.map (plusLeavesAt Cat leg K r)).sum := by
  have hs := (Cat.plusFrom_spec r.program K (leg := leg) (r.exprLegs K) r.exprs []).2 j hj
  simp only [List.length_nil, Nat.zero_add] at hs
  unfold plusLeavesAt envLeaves
  simp only [localAt, List.getD_eq_getElem _ _ hj]
  split
  · rename_i x hx
    rw [hs] at hx
    have hc := Cat.nodePlus_counts r.program hleg K (r.exprLegs K) _ j r.exprs[j] x hx
    refine hc.1.trans (Nat.add_le_add_left (le_of_eq ?_) _)
    congr 1
    refine List.map_congr_left fun k hk => ?_
    have hkj := hback j hj k hk
    simp only [envLeaves, hkj, ↓reduceIte]
  · exact Nat.zero_le _

variable (Cat leg K r) in
/-- The runs of the expansion of the node at an address (`0` where it has none). -/
def plusRunsAt (i : ℕ) : ℕ :=
  envRuns (fun k => (Cat.plusFrom r.program leg K (r.exprLegs K) 0 [] r.exprs).getD k none) i

variable (Cat K r) in
/-- The reads of the transports at the node at an address, when it is a rotation. -/
def rotAt (i : ℕ) : ℕ := Cat.rotReads r.program (r.exprLegs K) (r.exprs.getD i (.cup 0))

variable (Cat K r) in
/-- The weight of the runs of the node at an address: `P.arity + 1` for each local tensor, and the reads of the
transports at a rotation. -/
def runWeight (i : ℕ) : ℕ := (P.arity + 1) * r.localAt i + r.rotAt Cat K i

theorem plusRunsAt_le (hleg : PlusCatalogue.ReaderLegs leg) (hback : r.ExprsBackward) (j : ℕ)
    (hj : j < r.exprs.length) :
    plusRunsAt Cat leg K r j ≤ r.runWeight Cat K j + ((r.exprs[j]).refs.map (plusRunsAt Cat leg K r)).sum := by
  have hs := (Cat.plusFrom_spec r.program K (leg := leg) (r.exprLegs K) r.exprs []).2 j hj
  simp only [List.length_nil, Nat.zero_add] at hs
  unfold plusRunsAt envRuns
  simp only [runWeight, rotAt, localAt, List.getD_eq_getElem _ _ hj]
  split
  · rename_i x hx
    rw [hs] at hx
    have hc := Cat.nodePlus_counts r.program hleg K (r.exprLegs K) _ j r.exprs[j] x hx
    refine hc.2.trans (Nat.add_le_add_left (le_of_eq ?_) _)
    congr 1
    refine List.map_congr_left fun k hk => ?_
    have hkj := hback j hj k hk
    simp only [envRuns, hkj, ↓reduceIte]
  · exact Nat.zero_le _

/-- The nodes referred to by the first `n` nodes of the expressions. -/
def refsUpTo (r : Record) (n : ℕ) : List ℕ := (r.exprs.take n).flatMap ENode.refs

/-- The first `n` nodes that no node of the first `n` refers to. -/
def unused (r : Record) (n : ℕ) : Finset ℕ := (Finset.range n).filter fun i => i ∉ r.refsUpTo n

theorem refsUpTo_lt (hback : r.ExprsBackward) (n : ℕ) : ∀ c ∈ r.refsUpTo n, c + 1 < n := by
  intro c hc
  simp only [refsUpTo, List.mem_flatMap] at hc
  obtain ⟨e, he, hce⟩ := hc
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
  rw [List.getElem_take] at hce
  have hk' : k < n := by simp at hk; omega
  have hkl : k < r.exprs.length := by simp at hk; omega
  have := hback k hkl c hce
  omega

/-- **The leaves of the unused nodes are at most the local tensors so far**: every node is used at most once, by a
later node. -/
theorem sum_unused_le (hleg : PlusCatalogue.ReaderLegs leg) (hback : r.ExprsBackward) (hlin : r.RefsLinear) :
    ∀ n, n ≤ r.exprs.length →
      (∑ i ∈ r.unused n, plusLeavesAt Cat leg K r i) ≤ ∑ i ∈ Finset.range n, r.localAt i
  | 0, _ => by simp [unused]
  | n + 1, hn => by
      have ih := sum_unused_le hleg hback hlin n (by omega)
      have hnl : n < r.exprs.length := by omega
      set R := (r.exprs[n]).refs with hR
      have htake : r.refsUpTo (n + 1) = r.refsUpTo n ++ R := by
        simp only [refsUpTo, hR, List.take_add_one, List.getElem?_eq_getElem hnl, Option.toList_some,
          List.flatMap_append, List.flatMap_singleton]
      have hRlt : ∀ c ∈ R, c < n := hback n hnl
      -- every node of `R` is used only here
      have hcount : ∀ c, (r.refsUpTo n).count c + R.count c ≤ 1 := by
        intro c
        have h1 := hlin c
        have : r.exprs.flatMap ENode.refs = r.refsUpTo (n + 1) ++ (r.exprs.drop (n + 1)).flatMap ENode.refs := by
          rw [refsUpTo, ← List.flatMap_append, List.take_append_drop]
        rw [this, List.count_append, htake, List.count_append] at h1
        omega
      have hRnd : R.Nodup := List.nodup_iff_count_le_one.mpr fun c => by have := hcount c; omega
      have hRsub : R.toFinset ⊆ r.unused n := by
        intro c hc
        rw [List.mem_toFinset] at hc
        simp only [unused, Finset.mem_filter, Finset.mem_range]
        refine ⟨hRlt c hc, fun hc' => ?_⟩
        have h1 := hcount c
        have h2 := List.count_pos_iff.mpr hc
        have h3 := List.count_pos_iff.mpr hc'
        omega
      have hU : r.unused (n + 1) = insert n (r.unused n \ R.toFinset) := by
        ext i
        simp only [unused, htake, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_sdiff,
          List.mem_toFinset, List.mem_append, not_or]
        constructor
        · rintro ⟨hi, h1, h2⟩
          rcases Nat.lt_or_ge i n with h | h
          · exact Or.inr ⟨⟨h, h1⟩, h2⟩
          · exact Or.inl (by omega)
        · rintro (h0 | ⟨⟨h, h1⟩, h2⟩)
          · refine ⟨by omega, fun h' => ?_, fun h' => ?_⟩
            · have := refsUpTo_lt hback n _ h'; omega
            · have := hRlt _ h'; omega
          · exact ⟨by omega, h1, h2⟩
      have hnot : n ∉ r.unused n \ R.toFinset := by
        simp [unused]
      rw [hU, Finset.sum_insert hnot, Finset.sum_range_succ]
      have hsplit := Finset.sum_sdiff hRsub (f := plusLeavesAt Cat leg K r)
      rw [List.sum_toFinset _ hRnd] at hsplit
      have he : (R.map fun x => plusLeavesAt Cat leg K r x) = R.map (plusLeavesAt Cat leg K r) := rfl
      rw [he] at hsplit
      have hloc := plusLeavesAt_le (Cat := Cat) (K := K) hleg hback n hnl
      rw [← hR] at hloc
      omega

/-- **The leaves of the expansion of a node are at most the local tensors of all nodes.** -/
theorem leaves_plusAt_le (hleg : PlusCatalogue.ReaderLegs leg) (hback : r.ExprsBackward) (hlin : r.RefsLinear)
    (i : ℕ) : plusLeavesAt Cat leg K r i ≤ ∑ k ∈ Finset.range r.exprs.length, r.localAt k := by
  rcases Nat.lt_or_ge i r.exprs.length with hi | hi
  · have hmem : i ∈ r.unused (i + 1) := by
      simp only [unused, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, fun h => by have := refsUpTo_lt hback (i + 1) i h; omega⟩
    calc plusLeavesAt Cat leg K r i ≤ ∑ k ∈ r.unused (i + 1), plusLeavesAt Cat leg K r k :=
          Finset.single_le_sum (f := plusLeavesAt Cat leg K r) (fun _ _ => Nat.zero_le _) hmem
      _ ≤ ∑ k ∈ Finset.range (i + 1), r.localAt k := sum_unused_le hleg hback hlin (i + 1) (by omega)
      _ ≤ _ := Finset.sum_le_sum_of_subset (fun x hx => by simp only [Finset.mem_range] at hx ⊢; omega)
  · have hnone : (Cat.plusFrom r.program leg K (r.exprLegs K) 0 [] r.exprs).getD i none = none := by
      apply List.getD_eq_default
      rw [Cat.length_plusFrom r.program K (r.exprLegs K)]
      simp only [List.length_nil, Nat.zero_add]
      exact hi
    unfold plusLeavesAt envLeaves
    simp only [hnone]
    exact Nat.zero_le _

theorem below_le_pos (hB : r.ExprsBackward) : ∀ (f i : ℕ), i < r.exprs.length → ∀ j ∈ r.below f i, j ≤ i
  | 0, _, _, j, hj => by simp [Record.below] at hj
  | f + 1, i, hi, j, hj => by
      have hb : r.below (f + 1) i = i :: ((r.exprs.getD i (.cup 0)).refs).flatMap (r.below f) := rfl
      rw [hb, List.mem_cons, List.mem_flatMap] at hj
      rcases hj with rfl | ⟨k, hk, hjk⟩
      · exact le_refl _
      · rw [List.getD_eq_getElem _ _ hi] at hk
        have hki := hB i hi k hk
        exact le_trans (below_le_pos hB f k (by omega) j hjk) (by omega)

theorem sum_flatMap_localAt (l : List ℕ) (g : ℕ → List ℕ) :
    ((l.flatMap g).map r.localAt).sum = (l.map fun c => ((g c).map r.localAt).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem sum_flatMap_weight (w : ℕ → ℕ) (l : List ℕ) (g : ℕ → List ℕ) :
    ((l.flatMap g).map w).sum = (l.map fun c => ((g c).map w).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

/-- **The leaves of the expansion of a node are at most the local tensors of the nodes below it.** -/
theorem leaves_le_below (hleg : PlusCatalogue.ReaderLegs leg) (hback : r.ExprsBackward) :
    ∀ (f i : ℕ), i < f → plusLeavesAt Cat leg K r i ≤ ((r.below f i).map r.localAt).sum
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | f + 1, i, hi => by
    rcases Nat.lt_or_ge i r.exprs.length with hl | hl
    · have h₁ := plusLeavesAt_le (Cat := Cat) (K := K) hleg hback i hl
      have hb : r.below (f + 1) i = i :: ((r.exprs.getD i (.cup 0)).refs).flatMap (r.below f) := rfl
      have hg : r.exprs.getD i (.cup 0) = r.exprs[i] := List.getD_eq_getElem _ _ hl
      rw [hb, hg, List.map_cons, List.sum_cons, sum_flatMap_localAt]
      have h₂ : ((r.exprs[i]).refs.map (plusLeavesAt Cat leg K r)).sum ≤
          ((r.exprs[i]).refs.map fun c => ((r.below f c).map r.localAt).sum).sum := by
        apply List.sum_le_sum
        intro c hc
        exact leaves_le_below hleg hback f c (by have := hback i hl c hc; omega)
      omega
    · have hnone : (Cat.plusFrom r.program leg K (r.exprLegs K) 0 [] r.exprs).getD i none = none := by
        apply List.getD_eq_default
        rw [Cat.length_plusFrom r.program K (r.exprLegs K)]
        simp only [List.length_nil, Nat.zero_add]
        exact hl
      unfold plusLeavesAt envLeaves
      simp only [hnone]
      exact Nat.zero_le _

/-- **The leaves of the expansion of a node are at most the local tensors of all nodes**, when the nodes below it
are visited once each. -/
theorem leaves_plusAt_le_of_nodup (hleg : PlusCatalogue.ReaderLegs leg) (hback : r.ExprsBackward) (i : ℕ)
    (hnd : (r.below (r.exprs.length + 1) i).Nodup) :
    plusLeavesAt Cat leg K r i ≤ ∑ k ∈ Finset.range r.exprs.length, r.localAt k := by
  rcases Nat.lt_or_ge i r.exprs.length with hi | hi
  · have h₁ := leaves_le_below (Cat := Cat) (K := K) hleg hback (r.exprs.length + 1) i (by omega)
    have hsub : (r.below (r.exprs.length + 1) i).toFinset ⊆ Finset.range r.exprs.length := by
      intro x hx
      rw [List.mem_toFinset] at hx
      have := below_le_pos hback (r.exprs.length + 1) i hi x hx
      simp only [Finset.mem_range]; omega
    have h₂ : ((r.below (r.exprs.length + 1) i).map r.localAt).sum =
        ∑ k ∈ (r.below (r.exprs.length + 1) i).toFinset, r.localAt k := (List.sum_toFinset _ hnd).symm
    have h₃ := Finset.sum_le_sum_of_subset (f := r.localAt) hsub
    omega
  · have hnone : (Cat.plusFrom r.program leg K (r.exprLegs K) 0 [] r.exprs).getD i none = none := by
      apply List.getD_eq_default
      rw [Cat.length_plusFrom r.program K (r.exprLegs K)]
      simp only [List.length_nil, Nat.zero_add]
      exact hi
    unfold plusLeavesAt envLeaves
    simp only [hnone]
    exact Nat.zero_le _

/-- **The runs of the expansion of a node are at most the weights of the runs of the nodes below it.** -/
theorem runs_le_below (hleg : PlusCatalogue.ReaderLegs leg) (hback : r.ExprsBackward) :
    ∀ (f i : ℕ), i < f → plusRunsAt Cat leg K r i ≤ ((r.below f i).map (r.runWeight Cat K)).sum
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | f + 1, i, hi => by
    rcases Nat.lt_or_ge i r.exprs.length with hl | hl
    · have h₁ := plusRunsAt_le (Cat := Cat) (K := K) hleg hback i hl
      have hb : r.below (f + 1) i = i :: ((r.exprs.getD i (.cup 0)).refs).flatMap (r.below f) := rfl
      have hg : r.exprs.getD i (.cup 0) = r.exprs[i] := List.getD_eq_getElem _ _ hl
      rw [hb, hg, List.map_cons, List.sum_cons, sum_flatMap_weight]
      have h₂ : ((r.exprs[i]).refs.map (plusRunsAt Cat leg K r)).sum ≤
          ((r.exprs[i]).refs.map fun c => ((r.below f c).map (r.runWeight Cat K)).sum).sum := by
        apply List.sum_le_sum
        intro c hc
        exact runs_le_below hleg hback f c (by have := hback i hl c hc; omega)
      omega
    · have hnone : (Cat.plusFrom r.program leg K (r.exprLegs K) 0 [] r.exprs).getD i none = none := by
        apply List.getD_eq_default
        rw [Cat.length_plusFrom r.program K (r.exprLegs K)]
        simp only [List.length_nil, Nat.zero_add]
        exact hl
      unfold plusRunsAt envRuns
      simp only [hnone]
      exact Nat.zero_le _

/-- **The runs of the expansion of a node are at most the weights of the runs of all nodes**, when the nodes below
it are visited once each. -/
theorem runs_plusAt_le_of_nodup (hleg : PlusCatalogue.ReaderLegs leg) (hback : r.ExprsBackward) (i : ℕ)
    (hnd : (r.below (r.exprs.length + 1) i).Nodup) :
    plusRunsAt Cat leg K r i ≤ ∑ k ∈ Finset.range r.exprs.length, r.runWeight Cat K k := by
  rcases Nat.lt_or_ge i r.exprs.length with hi | hi
  · have h₁ := runs_le_below (Cat := Cat) (K := K) hleg hback (r.exprs.length + 1) i (by omega)
    have hsub : (r.below (r.exprs.length + 1) i).toFinset ⊆ Finset.range r.exprs.length := by
      intro x hx
      rw [List.mem_toFinset] at hx
      have := below_le_pos hback (r.exprs.length + 1) i hi x hx
      simp only [Finset.mem_range]; omega
    have h₂ : ((r.below (r.exprs.length + 1) i).map (r.runWeight Cat K)).sum =
        ∑ k ∈ (r.below (r.exprs.length + 1) i).toFinset, r.runWeight Cat K k := (List.sum_toFinset _ hnd).symm
    have h₃ := Finset.sum_le_sum_of_subset (f := r.runWeight Cat K) hsub
    omega
  · have hnone : (Cat.plusFrom r.program leg K (r.exprLegs K) 0 [] r.exprs).getD i none = none := by
      apply List.getD_eq_default
      rw [Cat.length_plusFrom r.program K (r.exprLegs K)]
      simp only [List.length_nil, Nat.zero_add]
      exact hi
    unfold plusRunsAt envRuns
    simp only [hnone]
    exact Nat.zero_le _

variable (Cat K r)

theorem localAt_le (g : ℕ) (hd : r.DetachedSmall g) (i : ℕ) : r.localAt i ≤ 2 + 16 * g := by
  unfold localAt
  rcases Nat.lt_or_ge i r.exprs.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]
    have hmem := List.getElem_mem hi
    generalize r.exprs[i] = e at hmem
    cases e with
    | detached t N =>
        have := hd _ hmem t N rfl
        simp only [localLeaves]; omega
    | _ => simp only [localLeaves]; omega
  · rw [List.getD_eq_default _ _ hi]; simp [localLeaves]

/-- **The leaves of the expansion `D⁺`**: at most `2 + 16 g` for each node of the expressions, when every detached
tree has fewer than `8 g` nodes. -/
theorem plusWithG_leaves (hleg : PlusCatalogue.ReaderLegs leg) (hback : r.ExprsBackward)
    (hnd : (r.below (r.exprs.length + 1) r.rootNode).Nodup) (g : ℕ) (hd : r.DetachedSmall g) :
    P.leaves (Record.plusWithG Cat leg K r).2 ≤ r.exprs.length * (2 + 16 * g) := by
  have hsum : ∑ k ∈ Finset.range r.exprs.length, r.localAt k ≤ r.exprs.length * (2 + 16 * g) := by
    have := Finset.sum_le_sum (s := Finset.range r.exprs.length) (fun k _ => localAt_le r g hd k)
    simpa using this
  have hle := leaves_plusAt_le_of_nodup (Cat := Cat) (K := K) hleg hback r.rootNode hnd
  unfold plusLeavesAt envLeaves at hle
  simp only [Record.plusWithG]
  split at hle
  · rename_i x hx
    have hx : (Cat.plusFrom r.program leg K (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none = some x := hx
    rw [hx, Option.getD_some]
    exact hle.trans hsum
  · rename_i hx
    have hx : (Cat.plusFrom r.program leg K (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none = none := hx
    rw [hx, Option.getD_none]
    simp

theorem stdLeg_readerLegs (starts : ℕ → ℕ → ℕ → Bool) : PlusCatalogue.ReaderLegs (Cat.stdLeg r.program starts) := by
  intro i j o a
  unfold PlusCatalogue.stdLeg
  split <;> simp

theorem stdLegS_readerLegs (sel starts : ℕ → ℕ → ℕ → Bool) :
    PlusCatalogue.ReaderLegs (Cat.stdLegS r.program sel starts) := by
  intro i j o a
  unfold PlusCatalogue.stdLegS
  split
  · simp
  · exact stdLeg_readerLegs Cat r starts i j o a

end Record

end SymPlGH.Paper.Section14Record
