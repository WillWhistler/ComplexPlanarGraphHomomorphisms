module

public import SymPlGH.Decision.Bounded.NormPrimrec
public import SymPlGH.Decision.Bounded.ShapeNorm
public import SymPlGH.Decision.Compile.Bal.SkelSupply

/-!
# The size of an extension of a skeleton, bounded by enumeration

Theorem 45.2 (ill-typed descriptions are discarded; Theorem 43.9 gives existence
and a finite list of shapes computed from the input) with Sections 43 and 44. A branch extends every
skeleton of a bounded shape by further slots and identities, and the size of this extension enters the size bound
of its shapes (`SkelSupply`).

When the extension is a computable function `Φ` of the skeleton and of data of a code type, its size is at most the
largest size of `Φ` over the listed values of bounded size (`maxEnum`, `extBound`, `extSize_le_extBound`). A
skeleton lies within its index bound and the literal bound of its declared slots (`SkelFacts.within`), so it is
listed by `tyEnum` together with the data (`SkelFacts.extSize_le`). The bound is computable (`extBound_computable`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Bounded

open SymPlGH.Algorithm.Language SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run

/-! ### The largest value at the listed values of bounded size -/

/-- **The largest value of `f` at the listed values of size at most `n`.** -/
def maxEnum (τ : Ty) (f : τ.denote → ℕ) (n : ℕ) : ℕ := ((tyEnum τ n).map f).foldr max 0

/-- If `x` has norm at most `n`, then `f x` is bounded by the maximum `maxEnum τ f n` of `f` over
    the enumerated values of norm at most `n`. -/
theorem le_maxEnum (τ : Ty) (f : τ.denote → ℕ) {x : τ.denote} {n : ℕ} (h : tyNorm τ x ≤ n) :
    f x ≤ maxEnum τ f n :=
  le_foldr_max (List.mem_map.2 ⟨x, mem_tyEnum τ x n h, rfl⟩)

/-- The right-fold maximum of a list from `y` is the maximum of `y` and the list maximum. -/
theorem foldr_max_eq (y : ℕ) : ∀ l : List ℕ, l.foldr max y = max y (l.foldr max 0)
  | [] => by simp
  | a :: l => by
    simp only [List.foldr_cons, foldr_max_eq y l]
    exact max_left_comm a y _

/-- The running maximum along the first `k` entries of a list. -/
theorem rec_max_eq {β : Type} (l : List β) (g : β → ℕ) (k : ℕ) (hk : k ≤ l.length) :
    Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => (l[i]?).elim acc fun x => max (g x) acc) k =
      ((l.take k).map g).foldr max 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < l.length := hk
    change Option.elim (l[k]?) _ _ = _
    rw [ih (Nat.le_of_lt hk'), List.getElem?_eq_getElem hk', List.take_add_one, List.getElem?_eq_getElem hk']
    simp only [Option.elim_some, Option.toList_some, List.map_append, List.map_cons, List.map_nil,
      List.foldr_append, List.foldr_cons, List.foldr_nil, Nat.max_zero]
    rw [foldr_max_eq (g l[k])]

/-- The maximum of a computable function over the enumerated values of bounded norm is computable. -/
theorem maxEnum_computable {α : Type} [Primcodable α] (τ : Ty) {f : α → τ.denote → ℕ}
    (hf : Computable fun p : α × τ.denote => f p.1 p.2) {n : α → ℕ} (hn : Computable n) :
    Computable fun a => maxEnum τ (f a) (n a) := by
  have hl : Computable fun a => tyEnum τ (n a) := (tyEnum_primrec τ).to_comp.comp hn
  have ho : Computable fun x : α × ℕ × ℕ => (tyEnum τ (n x.1))[x.2.1]? :=
    Computable.list_getElem?.comp (hl.comp Computable.fst) (Computable.fst.comp Computable.snd)
  have hg : Computable₂ fun (x : α × ℕ × ℕ) (y : τ.denote) => max (f x.1 y) x.2.2 :=
    (Primrec.nat_max.to_comp.comp (hf.comp (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.fst))).to₂
  have hstep' : Computable fun x : α × ℕ × ℕ =>
      ((tyEnum τ (n x.1))[x.2.1]?).elim x.2.2 fun y => max (f x.1 y) x.2.2 :=
    (Computable.option_casesOn ho (Computable.snd.comp Computable.snd) hg).of_eq fun x => by
      cases (tyEnum τ (n x.1))[x.2.1]? <;> rfl
  have hstep : Computable₂ fun (a : α) (p : ℕ × ℕ) => ((tyEnum τ (n a))[p.1]?).elim p.2 fun y => max (f a y) p.2 :=
    hstep'.to₂
  have hrec := Computable.nat_rec (f := fun a => (tyEnum τ (n a)).length) (g := fun _ : α => (0 : ℕ))
    (h := fun a p => ((tyEnum τ (n a))[p.1]?).elim p.2 fun y => max (f a y) p.2)
    (Computable.list_length.comp hl) (Computable.const 0) hstep
  refine hrec.of_eq fun a => ?_
  exact (rec_max_eq (tyEnum τ (n a)) (f a) _ le_rfl).trans (by rw [List.take_length]; rfl)

/-! ### Extensions computed from the skeleton -/

/-- **The size of appended slot entries and further identities.** -/
def extSize (m : List (ℕ × ℕ × Option (List (List NumC)))) (extra : List (List MTok × List MTok)) : ℕ :=
  tyNorm (.list Prog.slotT) m + tyNorm (.list Prog.extraT) extra

/-- **The size bound of the extensions computed by `Φ`** from a shape within `⟨B, L, 0⟩` and data of size at most
`n`. -/
def extBound (τ : Ty)
    (Φ : Shape → τ.denote → List (ℕ × ℕ × Option (List (List NumC))) × List (List MTok × List MTok))
    (B L n : ℕ) : ℕ :=
  maxEnum (.prod Prog.shapeT τ) (fun p => extSize (Φ p.1 p.2).1 (Φ p.1 p.2).2) (shapeNorm ⟨B, L, 0⟩ + n)

/-- The size of the extension of a shape within the bounds `B, L` by a value of norm at most `n` is
    bounded by the enumerated bound `extBound`. -/
theorem extSize_le_extBound (τ : Ty)
    (Φ : Shape → τ.denote → List (ℕ × ℕ × Option (List (List NumC))) × List (List MTok × List MTok))
    {s : Shape} {B L n : ℕ} (hs : s.Within ⟨B, L, 0⟩) {x : τ.denote} (hx : tyNorm τ x ≤ n) :
    extSize (Φ s x).1 (Φ s x).2 ≤ extBound τ Φ B L n := by
  have h := tyNorm_le_shapeNorm hs
  exact le_maxEnum (.prod Prog.shapeT τ) (fun p => extSize (Φ p.1 p.2).1 (Φ p.1 p.2).2) (x := (s, x))
    (show tyNorm Prog.shapeT s + tyNorm τ x ≤ shapeNorm ⟨B, L, 0⟩ + n by omega)

/-- The enumerated extension bound is computable when the extension map and the norm bound are. -/
theorem extBound_computable {α : Type} [Primcodable α] (τ : Ty)
    {Φ : α → Shape → τ.denote → List (ℕ × ℕ × Option (List (List NumC))) × List (List MTok × List MTok)}
    (hΦ : Computable fun p : α × Shape × τ.denote => Φ p.1 p.2.1 p.2.2) {B L n : α → ℕ}
    (hB : Computable B) (hL : Computable L) (hn : Computable n) :
    Computable fun a => extBound τ (Φ a) (B a) (L a) (n a) := by
  have h1 : Computable fun q : α × (Ty.prod Prog.shapeT τ).denote => Φ q.1 q.2.1 q.2.2 :=
    hΦ.comp (Computable.pair Computable.fst
      (Computable.pair (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)))
  have hsize : Computable fun q : α × (Ty.prod Prog.shapeT τ).denote =>
      extSize (Φ q.1 q.2.1 q.2.2).1 (Φ q.1 q.2.1 q.2.2).2 :=
    Primrec.nat_add.to_comp.comp ((tyNorm_primrec (.list Prog.slotT)).to_comp.comp (Computable.fst.comp h1))
      ((tyNorm_primrec (.list Prog.extraT)).to_comp.comp (Computable.snd.comp h1))
  have hN0 : Computable fun a => shapeNorm ⟨B a, L a, 0⟩ :=
    (shapeNorm_computable.comp (hB.pair (hL.pair (Computable.const (0 : ℕ))))).of_eq fun _ => rfl
  have hN : Computable fun a => shapeNorm ⟨B a, L a, 0⟩ + n a := Primrec.nat_add.to_comp.comp hN0 hn
  exact maxEnum_computable (f := fun a p => extSize (Φ a p.1 p.2).1 (Φ a p.1 p.2).2)
    (n := fun a => shapeNorm ⟨B a, L a, 0⟩ + n a) (.prod Prog.shapeT τ) hsize hN

end SymPlGH.Decision.Bounded

/-! ### Skeletons -/

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Compile SymPlGH.Decision.Run SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Bounded SymPlGH.Algorithm.Language

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {hz : 𝟙 z = 0} {prm : PairInts}
  {bnd : SkelInts → ℕ} {hs : List DSlot} {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}
  {s₀ : Shape} {A₀ : ℕ → FM}

/-- **A skeleton is within its index bound and the literal bound of its declared slots**, with no further
identities. -/
theorem SkelFacts.within (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) {dd L : ℕ} (hW : ∀ h ∈ hs, h.Within dd L) :
    s₀.Within ⟨bnd prm.skel, L, 0⟩ := by
  refine ⟨hF.bound, fun t ht l hl => ?_, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
    have hk' : k < s₀.mats.length := hk
    change (s₀.mats[k]'hk').2.2 = some l at hl
    by_cases hks : k < hs.length
    · have e := (hF.head k hks).1
      rw [List.getD_eq_getElem _ _ hk'] at e
      rw [e] at hl
      exact (hW _ (List.getElem_mem hks)).2.2.2 l hl
    · have e : (s₀.mats.getD k (0, 0, none)).2.2 = none := hF.lits k (Nat.le_of_not_lt hks)
      rw [List.getD_eq_getElem _ _ hk', hl] at e
      cases e
  · show tyNorm (.list Prog.extraT) s₀.extra ≤ 0
    rw [hF.extra]
    rfl

/-- **An extension computed from the skeleton by `Φ` has size at most `extBound`.** -/
theorem SkelFacts.extSize_le (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) {dd L : ℕ}
    (hW : ∀ h ∈ hs, h.Within dd L) {τ : Ty}
    (Φ : Shape → τ.denote → List (ℕ × ℕ × Option (List (List NumC))) × List (List MTok × List MTok))
    {x : τ.denote} {n : ℕ} (hx : tyNorm τ x ≤ n) {tl : List DSlot} {extra : List (List MTok × List MTok)}
    (hΦ : Φ s₀ x = (tl.map DSlot.entry, extra)) :
    tyNorm (.list Prog.slotT) (tl.map DSlot.entry) + tyNorm (.list Prog.extraT) extra ≤
      extBound τ Φ (bnd prm.skel) L n := by
  have h := extSize_le_extBound τ Φ (hF.within hW) hx
  rw [hΦ] at h
  exact h

end SymPlGH.Decision.Compile.Bal
