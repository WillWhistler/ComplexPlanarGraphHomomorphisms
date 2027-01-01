module

public import SymPlGH.Even.Direct.CopyPassage

/-!
# Sums over ribbon assignments with independent factors

Lemma 14.34, in the form used to evaluate a whole drawing: a
contraction is the iterated sum `sumCol` over the ribbons of a product of local factors, and
a factor that does not read a group of ribbons leaves the sum over that group.

* `Indep f S`: the factor `f` does not read the ribbons `S`.
* `sumCol_finset_sum`: the sum over ribbons commutes with a finite sum.
* `sumCol_mul_split`: two factors reading disjoint groups of summed ribbons give the product
  of the two sums.
* `sumCol_indep`: a sum over ribbons is itself independent of the ribbons it sums.
* `sumCol_single`: the sum over one ribbon of a one-letter word is the sum over its colours.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH
open scoped BigOperators

variable {K : Type} [CommRing K] (dim : ℕ → ℕ) (word : ℕ → Word)

omit [CommRing K] in
/-- The factor `f` does not read the ribbons `S`. -/
def Indep (f : (ℕ → List ℕ) → K) (S : List ℕ) : Prop :=
  ∀ c e l, e ∈ S → f (Function.update c e l) = f c

omit [CommRing K] in
/-- Independence of a set passes to smaller sets. -/
theorem Indep.mono {f : (ℕ → List ℕ) → K} {S S' : List ℕ} (h : Indep f S) (sub : ∀ e ∈ S', e ∈ S) :
    Indep f S' := fun c e l he => h c e l (sub e he)

/-- Products of independent factors are independent. -/
theorem Indep.mul {f g : (ℕ → List ℕ) → K} {S : List ℕ} (hf : Indep f S) (hg : Indep g S) :
    Indep (fun c => f c * g c) S := fun c e l he => by
  simp only
  rw [hf c e l he,hg c e l he]

omit [CommRing K] in
/-- Constants are independent. -/
theorem indep_const (a : K) (S : List ℕ) : Indep (fun _ => a) S := fun _ _ _ _ => rfl

/-- The sum over ribbons commutes with a finite sum. -/
theorem sumCol_finset_sum {ι : Type} (s : Finset ι) (es : List ℕ) (F : ι → (ℕ → List ℕ) → K)
    (c : ℕ → List ℕ) :
    sumCol dim word es (fun c' => ∑ i ∈ s, F i c') c = ∑ i ∈ s, sumCol dim word es (F i) c := by
  induction es generalizing c with
  | nil => rfl
  | cons e es ih =>
      simp only [sumCol]
      rw [← sumOver_finset_sum]
      congr 1
      funext l
      exact ih _

/-- Updating a ribbon outside the summed list commutes with the sum. -/
theorem sumCol_update_outside (es : List ℕ) (f : (ℕ → List ℕ) → K) (c : ℕ → List ℕ) (e : ℕ) (l : List ℕ)
    (out : e ∉ es) (hf : Indep f [e]) :
    sumCol dim word es f (Function.update c e l) = sumCol dim word es f c := by
  induction es generalizing c with
  | nil => exact hf c e l List.mem_cons_self
  | cons e' es ih =>
      simp only [sumCol]
      have ne : e ≠ e' := fun h => out (h ▸ List.mem_cons_self)
      congr 1
      funext l'
      rw [Function.update_comm ne]
      apply ih
      exact fun h => out (List.mem_cons_of_mem e' h)

/-- A sum over the ribbons `es` of a factor that does not read `S` (outside `es`) does not read
`S`. -/
theorem sumCol_indep (es : List ℕ) (f : (ℕ → List ℕ) → K) (S : List ℕ) (hf : Indep f S)
    (apart : ∀ e ∈ S, e ∉ es) : Indep (fun c => sumCol dim word es f c) S := by
  intro c e l he
  exact sumCol_update_outside dim word es f c e l (apart e he) (fun c' e' l' h' => by
    rw [List.mem_singleton.mp h']
    exact hf c' e l' he)

/-- **Two independent factors** (Section 14): if `f` does not read `J` and `g` does not read
`I`, the sum over `I ++ J` of `f g` is the product of the two sums. -/
theorem sumCol_mul_split (I J : List ℕ) (f g : (ℕ → List ℕ) → K) (hf : Indep f J) (hg : Indep g I)
    (apart : ∀ e ∈ I, e ∉ J) (c : ℕ → List ℕ) :
    sumCol dim word (I ++ J) (fun c' => f c' * g c') c = sumCol dim word I f c * sumCol dim word J g c := by
  rw [sumCol_append]
  have inner : ∀ c', sumCol dim word J (fun c'' => f c'' * g c'') c' = f c' * sumCol dim word J g c' :=
    fun c' => sumCol_mul_left dim word J f g (fun c'' e l he => hf c'' e l he) c'
  simp only [inner]
  have outer : Indep (fun c' => sumCol dim word J g c') I :=
    sumCol_indep dim word J g I hg fun e he heJ => apart e he heJ
  rw [show (fun c' => f c' * sumCol dim word J g c') = (fun c' => sumCol dim word J g c' * f c') from
    funext fun _ => mul_comm _ _]
  rw [sumCol_mul_left dim word I _ f (fun c'' e l he => outer c'' e l he) c,mul_comm]

omit [CommRing K] in
/-- A list of blocks (summed ribbons and a factor) whose factors do not read the ribbons of the
other blocks. -/
def BlocksApart : List (List ℕ × ((ℕ → List ℕ) → K)) → Prop
  | [] => True
  | b :: bs => Indep b.2 (bs.flatMap Prod.fst) ∧ (∀ b' ∈ bs, Indep b'.2 b.1) ∧ BlocksApart bs

/-- Products of a list of independent factors are independent. -/
theorem indep_prod (fs : List ((ℕ → List ℕ) → K)) (S : List ℕ) (h : ∀ f ∈ fs, Indep f S) :
    Indep (fun c => (fs.map fun f => f c).prod) S := by
  induction fs with
  | nil => exact indep_const 1 S
  | cons f fs ih =>
      simp only [List.map_cons,List.prod_cons]
      exact Indep.mul (h f List.mem_cons_self) (ih fun f' hf' => h f' (List.mem_cons_of_mem f hf'))

/-- **Independent blocks** (Section 14): the sum over the ribbons of all blocks of the product of
their factors is the product of the sums of the blocks. -/
theorem sumCol_prod_blocks (blocks : List (List ℕ × ((ℕ → List ℕ) → K)))
    (distinct : (blocks.flatMap Prod.fst).Nodup) (apart : BlocksApart blocks) (c : ℕ → List ℕ) :
    sumCol dim word (blocks.flatMap Prod.fst) (fun c' => (blocks.map fun b => b.2 c').prod) c =
      (blocks.map fun b => sumCol dim word b.1 b.2 c).prod := by
  induction blocks with
  | nil => rfl
  | cons b bs ih =>
      obtain ⟨headApart,tailApart,restApart⟩ := apart
      simp only [List.flatMap_cons,List.map_cons,List.prod_cons] at distinct ⊢
      have rest := indep_prod (bs.map fun b' => b'.2) b.1 fun f hf => by
        obtain ⟨b',hb',rfl⟩ := List.mem_map.mp hf
        exact tailApart b' hb'
      have rest' : Indep (fun c' => (bs.map fun b' => b'.2 c').prod) b.1 := by
        intro c' e l he
        have := rest c' e l he
        simpa only [List.map_map,Function.comp_def] using this
      rw [sumCol_mul_split dim word b.1 (bs.flatMap Prod.fst) b.2 _ headApart rest'
        (fun e he heJ => List.disjoint_of_nodup_append distinct he heJ) c]
      congr 1
      simpa only [List.map_map] using ih (List.nodup_append.mp distinct).2.1 restApart

/-- The sum over one ribbon of a one-letter word is the sum over the colours of its letter. -/
theorem sumCol_single (e x : ℕ) (single : word e = [(x,false)]) (f : (ℕ → List ℕ) → K) (c : ℕ → List ℕ) :
    sumCol dim word [e] f c = ∑ i : Fin (dim x), f (Function.update c e [i.val]) := by
  simp only [sumCol,single,sumOver]

end SymPlGH.Record.Direct
