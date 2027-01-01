module

public import SymPlGH.Hardness.Sorted.CyclesGenerated
public import SymPlGH.Hardness.Sorted.CyclesMirror

/-!
# Mirrors pushed to the leaves

The conjugate mirror `f ↦ (l ↦ conj (f l.reverse))` commutes with the
plane operations up to a reindexing: it reverses the order of a
juxtaposition, moves a contraction from the left position `m` to the
right position `k`, inverts a rotation, conjugates tied weights and
scalars, and fixes the equality. So every generated member is generated
without the mirror from the palette and the mirrors of its atoms.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open PlanarHom.Boolean (Cube)
open SymPlGH.Core
open scoped ComplexConjugate

variable {e : ℕ} {G : Type}

/-- The conjugate mirror is an involution. -/
@[simp] theorem mirrorT_mirrorT (f : Tensor e) : mirrorT (mirrorT f) = f := by
  funext l
  simp [mirrorT]

/-- **Mirror-free generation**: the palette atoms and their mirrors, the
equality and the tied frame edges, closed under the plane operations
other than the mirror. -/
inductive GenFree (group : Fin e → G) (S : Subfield ℂ) (pal : ℕ → Set (Tensor e)) :
    ℕ → Tensor e → Prop
  | atom {n : ℕ} {f : Tensor e} : f ∈ pal n → GenFree group S pal n f
  | atomMirror {n : ℕ} {f : Tensor e} : f ∈ pal n → GenFree group S pal n (mirrorT f)
  | equality : GenFree group S pal 3 eq3
  | tied (w : G → Bool → ℂ) : (∀ g t, w g t ∈ S) →
      GenFree group S pal 2 (ofBinary (tiedEdge group w))
  | congr {n : ℕ} {f g : Tensor e} : GenFree group S pal n f →
      (∀ l : List (Cube e), l.length = n → f l = g l) → GenFree group S pal n g
  | smul {n : ℕ} {f : Tensor e} (c : ℂ) : c ∈ S → GenFree group S pal n f →
      GenFree group S pal n (fun l => c * f l)
  | juxt {m n : ℕ} {f g : Tensor e} : GenFree group S pal m f → GenFree group S pal n g →
      GenFree group S pal (m + n) (fun l => f (l.take m) * g (l.drop m))
  | contract {m k : ℕ} {f : Tensor e} : GenFree group S pal (m + 2 + k) f →
      GenFree group S pal (m + k) (fun l => ∑ z : Cube e, f (l.take m ++ z :: z :: l.drop m))
  | rotate {n : ℕ} {f : Tensor e} : GenFree group S pal n f →
      GenFree group S pal n (fun l => f (l.rotate 1))

variable {group : Fin e → G} {S : Subfield ℂ} {pal : ℕ → Set (Tensor e)}

namespace GenFree

/-- Every mirror-free generated member is a generated member. -/
theorem to_gen_mem {n : ℕ} {f : Tensor e} (h : GenFree group S pal n f) : GenMem group S pal n f := by
  induction h with
  | atom h => exact .atom h
  | atomMirror h => exact .mirror (.atom h)
  | equality => exact .equality
  | tied w hw => exact .tied w hw
  | congr _ h ih => exact .congr ih h
  | smul c hc _ ih => exact .smul c hc ih
  | juxt _ _ ihf ihg => exact .juxt ihf ihg
  | contract _ ih => exact .contract ih
  | rotate _ ih => exact .rotate ih

/-- A mirror-free generated member of arity `n` is one of any equal arity. -/
theorem cast {n n' : ℕ} {f : Tensor e} (h : GenFree group S pal n f) (hn : n = n') :
    GenFree group S pal n' f :=
  hn ▸ h

/-- Iterated rotations. -/
theorem rotateN {n : ℕ} {f : Tensor e} (h : GenFree group S pal n f) (j : ℕ) :
    GenFree group S pal n (fun l => f (l.rotate j)) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    refine .congr (.rotate ih) fun l _ => ?_
    simp only [List.rotate_rotate, Nat.add_comm 1 j]

end GenFree

/-- Boolean characters are real. -/
theorem conj_booleanCharacter (c x : Cube e) :
    conj (booleanCharacter c x : ℂ) = booleanCharacter c x := by
  unfold booleanCharacter
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- Tied edges are symmetric. -/
theorem tiedEdge_symm (w : G → Bool → ℂ) (x y : Cube e) :
    tiedEdge group w y x = tiedEdge group w x y := by
  simp only [tiedEdge, Matrix.of_apply, mul_comm (booleanCharacter _ y : ℂ)]

/-- The conjugate of a tied edge is the tied edge of the conjugate weights. -/
theorem conj_tiedEdge (w : G → Bool → ℂ) (x y : Cube e) :
    conj (tiedEdge group w x y) = tiedEdge group (fun g t => conj (w g t)) x y := by
  simp only [tiedEdge, tiedWeight, Matrix.of_apply, map_sum, map_mul, map_prod,
    conj_booleanCharacter]

/-- **Mirrors pushed to the leaves.** -/
theorem GenFree.mirror (hS : ∀ z ∈ S, conj z ∈ S) {n : ℕ} {f : Tensor e}
    (h : GenFree group S pal n f) : GenFree group S pal n (mirrorT f) := by
  induction h with
  | atom h => exact .atomMirror h
  | atomMirror h => simpa using GenFree.atom h
  | equality =>
    refine .congr .equality fun l hl => ?_
    match l, hl with
    | [a, b, c], _ =>
      simp only [mirrorT, eq3, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.getD_cons_zero, List.getD_cons_succ]
      by_cases h1 : a = b <;> by_cases h2 : b = c <;> simp [h1, h2, eq_comm]
  | tied w hw =>
    refine .congr (.tied (fun g t => conj (w g t)) fun g t => hS _ (hw g t)) fun l hl => ?_
    match l, hl with
    | [x, y], _ =>
      simp only [mirrorT, ofBinary, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.getD_cons_zero, List.getD_cons_succ]
      rw [tiedEdge_symm, conj_tiedEdge]
  | congr _ h ih =>
    refine .congr ih fun l hl => ?_
    simp only [mirrorT]
    rw [h l.reverse (by simpa using hl)]
  | smul c hc _ ih =>
    refine .congr (.smul (conj c) (hS c hc) ih) fun l _ => ?_
    simp [mirrorT]
  | @juxt m n f g _ _ ihf ihg =>
    refine (GenFree.juxt ihg ihf).cast (Nat.add_comm n m) |>.congr fun l hl => ?_
    have hm : l.length - m = n := by omega
    have hn : l.length - n = m := by omega
    simp only [mirrorT, List.take_reverse, List.drop_reverse, hm, map_mul]
    rw [mul_comm]
  | @contract m k f _ ih =>
    have ih' := ih.cast (show m + 2 + k = k + 2 + m by omega)
    refine (GenFree.contract ih').cast (Nat.add_comm k m) |>.congr fun l hl => ?_
    simp only [mirrorT, map_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 2
    have hk : l.length - m = k := by omega
    rw [List.take_reverse, List.drop_reverse, hk]
    simp [List.reverse_append]
  | @rotate n f _ ih =>
    refine (ih.rotateN (n - 1 % n)).congr fun l hl => ?_
    simp only [mirrorT]
    rw [List.rotate_reverse, hl]

/-- **Every generated member is generated without the mirror.** -/
theorem GenMem.to_gen_free (hS : ∀ z ∈ S, conj z ∈ S) {n : ℕ} {f : Tensor e}
    (h : GenMem group S pal n f) : GenFree group S pal n f := by
  induction h with
  | atom h => exact .atom h
  | equality => exact .equality
  | tied w hw => exact .tied w hw
  | congr _ h ih => exact .congr ih h
  | smul c hc _ ih => exact .smul c hc ih
  | juxt _ _ ihf ihg => exact .juxt ihf ihg
  | contract _ ih => exact .contract ih
  | rotate _ ih => exact .rotate ih
  | mirror _ ih => exact ih.mirror hS

end SymPlGH.Hardness.Sorted.Cycles
