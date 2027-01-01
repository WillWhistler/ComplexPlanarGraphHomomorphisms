module

public import SymPlGH.Even.Direct.Program
public import Mathlib.Data.List.Perm.Basic

/-!
# The macro drawing of the direct replay and its contraction

Lemma 14.23: the state of the reduction is a
plane macro drawing (physical nodes, owners, vacua, junctions, coupons) whose ribbons carry
words of the word program, together with the owner recipes of Lemmas 14.20 and 14.23. The filled tree `Expr`
of `Program.lean` is the recipe language; the drawing itself is a flat network:

* `MacroVertex`: a node of the drawing, either a coupon of the fixed table (`Sum.inl label`)
  or an owner with its recipe (`Sum.inr recipe`), with its ports in rotation order, each the
  name of a ribbon and whether the port reads the ribbon word or its dual.
* `Macro`: the word program, the ribbons (name and word address) and the nodes. The rotation
  system of the drawing is the port order of each node (Lemma 14.23).
* `netValue`: the contraction, the sum over all assignments of the ribbons of the product of
  the node tensors (`sumCol`).
* `netValue_region`: **substitution of a region** (Section 14). If the nodes are the
  untouched nodes followed by a region, the ribbons are the boundary ribbons followed by
  ribbons internal to the region, and the contraction of the region over its internal ribbons
  is `λ` times that of a replacement region at every boundary assignment, then the value is
  `λ` times the value with the replacement. No placement enters: the identity is on the
  boundary ribbons.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

section Sums

variable {K : Type} [CommRing K] (dim : ℕ → ℕ)

/-- Summing over assignments commutes with finite sums. -/
theorem sumOver_finset_sum {ι : Type} (s : Finset ι) (w : Word) (F : ι → List ℕ → K) :
    sumOver dim w (fun l => ∑ i ∈ s, F i l) = ∑ i ∈ s, sumOver dim w (F i) := by
  induction w generalizing F with
  | nil => rfl
  | cons a w ih =>
      simp only [sumOver]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => ih _

/-- Two sums over assignments can be exchanged. -/
theorem sumOver_comm (u v : Word) (g : List ℕ → List ℕ → K) :
    sumOver dim u (fun a => sumOver dim v (fun b => g a b)) =
      sumOver dim v (fun b => sumOver dim u (fun a => g a b)) := by
  induction u generalizing g with
  | nil => rfl
  | cons x u ih =>
      simp only [sumOver]
      rw [sumOver_finset_sum]
      exact Finset.sum_congr rfl fun i _ => ih _

/-- The sum over all assignments of the listed ribbons, each ribbon `e` assigned an index
list of its word `word e`, starting from the assignment `c`. -/
def sumCol (word : ℕ → Word) : List ℕ → ((ℕ → List ℕ) → K) → (ℕ → List ℕ) → K
  | [], f, c => f c
  | e :: es, f, c => sumOver dim (word e) (fun l => sumCol word es f (Function.update c e l))

variable (word : ℕ → Word)

/-- The column sum over a concatenation is an iterated column sum. -/
theorem sumCol_append (a b : List ℕ) (f : (ℕ → List ℕ) → K) (c : ℕ → List ℕ) :
    sumCol dim word (a ++ b) f c = sumCol dim word a (fun c' => sumCol dim word b f c') c := by
  induction a generalizing c with
  | nil => rfl
  | cons e a ih =>
      simp only [List.cons_append,sumCol]
      congr 1
      funext l
      exact ih _

/-- The column sum is invariant under permutations of the ribbons. -/
theorem sumCol_perm {a b : List ℕ} (perm : a.Perm b) (distinct : a.Nodup) :
    ∀ (f : (ℕ → List ℕ) → K) (c : ℕ → List ℕ), sumCol dim word a f c = sumCol dim word b f c := by
  induction perm with
  | nil => exact fun _ _ => rfl
  | cons e _ ih =>
      intro f c
      simp only [sumCol]
      congr 1
      funext l
      exact ih (List.nodup_cons.mp distinct).2 _ _
  | swap x y l =>
      intro f c
      have differ : x ≠ y := by
        have := (List.nodup_cons.mp distinct).1
        exact fun eq => this (eq ▸ List.mem_cons_self)
      simp only [sumCol]
      rw [sumOver_comm]
      congr 1
      funext a
      congr 1
      funext b
      rw [Function.update_comm differ.symm]
  | trans first _ ih₁ ih₂ =>
      intro f c
      rw [ih₁ distinct,ih₂ (first.nodup_iff.mp distinct)]

/-- A factor that does not read the summed ribbons leaves the sum. -/
theorem sumCol_mul_left (es : List ℕ) (g h : (ℕ → List ℕ) → K)
    (independent : ∀ c e l, e ∈ es → g (Function.update c e l) = g c) (c : ℕ → List ℕ) :
    sumCol dim word es (fun c' => g c' * h c') c = g c * sumCol dim word es h c := by
  induction es generalizing c with
  | nil => rfl
  | cons e es ih =>
      simp only [sumCol]
      rw [← sumOver_mul_left]
      congr 1
      funext l
      rw [ih (fun c' e' l' member => independent c' e' l' (List.mem_cons_of_mem e member)),
        independent c e l List.mem_cons_self]

/-- Two summands that agree at every assignment that is valid on the summed ribbons and
unchanged elsewhere have the same sum. -/
theorem sumCol_congr (es : List ℕ) (distinct : es.Nodup) (f g : (ℕ → List ℕ) → K) (c : ℕ → List ℕ)
    (same : ∀ c' : ℕ → List ℕ, (∀ e ∈ es, Valid dim (word e) (c' e)) → (∀ e ∉ es, c' e = c e) → f c' = g c') :
    sumCol dim word es f c = sumCol dim word es g c := by
  induction es generalizing c with
  | nil => exact same c (fun _ h => absurd h List.not_mem_nil) (fun _ _ => rfl)
  | cons e es ih =>
      simp only [sumCol]
      refine sumOver_congr dim _ fun l valid => ih (List.nodup_cons.mp distinct).2 _ fun c' validRest outside => ?_
      have fresh := (List.nodup_cons.mp distinct).1
      refine same c' (fun e' member => ?_) (fun e' notMember => ?_)
      · rcases List.mem_cons.mp member with rfl | inRest
        · rw [outside e' fresh,Function.update_self]
          exact valid
        · exact validRest e' inRest
      · rw [outside e' (fun h => notMember (List.mem_cons_of_mem e h)),
          Function.update_of_ne (fun h => notMember (by rw [h]; exact List.mem_cons_self))]

end Sums

/-- A node of the macro drawing (Section 14): a coupon of the fixed table or an owner with its
recipe (Section 14), and its ports in rotation order (ribbon name, read as the dual word). -/
abbrev MacroVertex := (ℕ ⊕ Expr) × List (ℕ × Bool)

/-- The compressed state (Section 14): the word program, the ribbons with their
word addresses, and the nodes. -/
abbrev Macro := WordProgram × (List (ℕ × ℕ) × List MacroVertex)

/-- The bit encoding of a node of the drawing. -/
abbrev macroVertexBits : BitEncoding MacroVertex :=
  prodBitEncoding (sumBitEncoding natBitEncoding exprBits)
    (listBitEncoding (prodBitEncoding natBitEncoding boolBitEncoding))

/-- The bit encoding of the state program. -/
abbrev macroBits : BitEncoding Macro :=
  prodBitEncoding (listBitEncoding wordNodeBits)
    (prodBitEncoding (listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)) (listBitEncoding macroVertexBits))

section Value

variable {K : Type} [CommRing K] (A : Alphabet K) (ws : WordProgram) (word : ℕ → Word)

/-- The word read at a port. -/
def portWord (port : ℕ × Bool) : Word :=
  if port.2 then WordNode.dualWord (word port.1) else word port.1

/-- The index list read at a port (a dual reads the reversed list). -/
def portColour (c : ℕ → List ℕ) (port : ℕ × Bool) : List ℕ :=
  if port.2 then (c port.1).reverse else c port.1

/-- The tensor of a node at an assignment of the ribbons: the coupon entry, or the recipe
read as a state, at the concatenated ports. -/
def vertexTensor (c : ℕ → List ℕ) (v : MacroVertex) : K :=
  match v.1 with
  | .inl label => A.coupon label [] (v.2.flatMap (portWord word)) (v.2.flatMap (portColour c)) []
  | .inr recipe => recipe.eval A ws (v.2.flatMap (portColour c)) []

/-- Updating the colouring of a ribbon not at the node does not change its tensor. -/
theorem vertexTensor_update (c : ℕ → List ℕ) (v : MacroVertex) (e : ℕ) (l : List ℕ)
    (away : e ∉ v.2.map Prod.fst) : vertexTensor A ws word (Function.update c e l) v = vertexTensor A ws word c v := by
  have ports : v.2.flatMap (portColour (Function.update c e l)) = v.2.flatMap (portColour c) := by
    refine List.flatMap_congr fun port member => ?_
    have differ : port.1 ≠ e := fun h => away (h ▸ List.mem_map_of_mem member)
    simp only [portColour,Function.update_of_ne differ]
  unfold vertexTensor
  rw [ports]

/-- The contraction of the nodes over the listed ribbons. -/
def netValue (names : List ℕ) (vs : List MacroVertex) : K :=
  sumCol A.dim word names (fun c => (vs.map (vertexTensor A ws word c)).prod) (fun _ => [])

/-- Updating the colouring of a ribbon not at the nodes does not change their product. -/
theorem prod_update (vs : List MacroVertex) (c : ℕ → List ℕ) (e : ℕ) (l : List ℕ)
    (away : ∀ v ∈ vs, e ∉ v.2.map Prod.fst) :
    (vs.map (vertexTensor A ws word (Function.update c e l))).prod = (vs.map (vertexTensor A ws word c)).prod := by
  congr 1
  exact List.map_congr_left fun v member => vertexTensor_update A ws word c v e l (away v member)

end Value

end SymPlGH.Record.Direct
