module

public import SymPlGH.Paper.Section14RecordMoveClearVertexMarkPushes
public import SymPlGH.Paper.Section14RecordMoveClearVertexMarkYank

/-!
# The cups and the ghosts of the marks dropped (proof of Theorem 14.10, `Clearing`)

Dropping the two marks of a normal form (`pushes_dropMarks`) is compatible with the maps: summing over the sides of
the two chains over the marks (ghosts once the marks are stripped) against their cups and the cups of the normal form
gives the cups of the normal form without the marks, a function reading the renamed sides of the stack reading the
new names instead (`DropV`, `pushes_dropMarks_val`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- The first sides of a stack, outermost first. -/
def nearFlat (ps : List (Word × List ℕ × List ℕ)) : List ℕ := (ps.map fun x => x.2.1).flatten

/-- The second sides of a stack, innermost first. -/
def farFlat (ps : List (Word × List ℕ × List ℕ)) : List ℕ := (ps.reverse.map fun x => x.2.2).flatten

/-- The sides of the chains over the marks. -/
def ghostLegs (ch : List CTree) : List ℕ := (ch.filter CTree.isMarkChain).flatMap CTree.legs

/-- The cups of the chains over the marks, as ghosts. -/
def ghostProd (ch : List CTree) (ℓ : ℕ → ℕ) : ℂ := ((ch.filter CTree.isMarkChain).map fun c => c.cupInd ℓ).prod

/-- **The values across dropping the marks**: summing over the sides of the chains over the marks, against their cups
as ghosts and the cups `cu`, a function that reads no side of those chains but the renamed sides `A` gives the cups
`cu'` and the function reading `B` for `A`, when the new names `B` and the names `Bn` take values in range. -/
def DropV (L : ℕ → Letter) (rng : ℕ → ℕ) (ch : List CTree) (cu cu' : List (Word × List ℕ × List ℕ))
    (A B Bn : List ℕ) : Prop :=
  (∀ n ∈ A, n ∈ ghostLegs ch) ∧ A.length = B.length ∧ A.map L = B.map L ∧
  ∀ (ℓ : ℕ → ℕ) (G : (ℕ → ℕ) → ℂ), (∀ n ∈ B ++ Bn, ℓ n < rng n) →
    (∀ ℓ₁ ℓ₂ : ℕ → ℕ, (∀ n, (n ∉ ghostLegs ch ∨ n ∈ A) → ℓ₁ n = ℓ₂ n) → G ℓ₁ = G ℓ₂) →
    sumVars rng (ghostLegs ch) (fun ℓ₁ => ghostProd ch ℓ₁ * cupsVal cu ℓ₁ * G ℓ₁) ℓ =
      cupsVal cu' ℓ * G (ℓ ∘ renameLegs A B)

/-- **All names distinct**: the sides of the stack, the legs of the tree and the names of the cups. -/
def DropNd (ps : StripStack) (X : CTree) (cu : List (Word × List ℕ × List ℕ)) : Prop :=
  (nearFlat ps ++ farFlat ps ++ X.legs ++ cupLegs cu).Nodup

/-- **The letters of the sides of a stack** read its strings: the first sides the dual word, the second the word. -/
def StackLetters (L : ℕ → Letter) (ps : StripStack) : Prop :=
  ∀ x ∈ ps, x.2.1.map L = WordNode.dualWord x.1 ∧ x.2.2.map L = x.1

/-- **The letters of the cups**: the first side the word, the second its flip. -/
def CupLetters (L : ℕ → Letter) (cu : List (Word × List ℕ × List ℕ)) : Prop :=
  ∀ y ∈ cu, y.2.1.map L = y.1 ∧ y.2.2.map L = y.1.map flipLetter

theorem ghostLegs_append (ch₁ ch₂ : List CTree) : ghostLegs (ch₁ ++ ch₂) = ghostLegs ch₁ ++ ghostLegs ch₂ := by
  simp [ghostLegs, List.filter_append]

theorem ghostProd_append (ch₁ ch₂ : List CTree) (ℓ : ℕ → ℕ) :
    ghostProd (ch₁ ++ ch₂) ℓ = ghostProd ch₁ ℓ * ghostProd ch₂ ℓ := by
  simp [ghostProd, List.filter_append]

theorem ghostLegs_nil_of {ch : List CTree} (h : ch.filter (fun c => !c.isMarkChain) = ch) : ghostLegs ch = [] := by
  unfold ghostLegs
  rw [List.flatMap_eq_nil_iff]
  intro c hc
  have hc' := (List.mem_filter.mp hc).2
  have : c ∈ ch.filter (fun c => !c.isMarkChain) := by rw [h]; exact (List.mem_filter.mp hc).1
  simp [hc'] at this

theorem ghostProd_one_of {ch : List CTree} (h : ch.filter (fun c => !c.isMarkChain) = ch) (ℓ : ℕ → ℕ) :
    ghostProd ch ℓ = 1 := by
  unfold ghostProd
  have e : ch.filter CTree.isMarkChain = [] := by
    rw [List.filter_eq_nil_iff]
    intro c hc hm
    have : c ∈ ch.filter (fun c => !c.isMarkChain) := by rw [h]; exact hc
    simp [hm] at this
  rw [e]; rfl

theorem cupsVal_append' (cu₁ cu₂ : List (Word × List ℕ × List ℕ)) (ℓ : ℕ → ℕ) :
    cupsVal (cu₁ ++ cu₂) ℓ = cupsVal cu₁ ℓ * cupsVal cu₂ ℓ := by
  simp [cupsVal, List.map_append, List.prod_append]

theorem cupsVal_cons' (x : Word × List ℕ × List ℕ) (cu : List (Word × List ℕ × List ℕ)) (ℓ : ℕ → ℕ) :
    cupsVal (x :: cu) ℓ = joinVal x.2.1 x.2.2 ℓ * cupsVal cu ℓ := by
  simp [cupsVal]


/-! ## Sides of stacks -/

theorem legs_stackOn_leaf_cv (s : List (Word × List ℕ × List ℕ)) (m : ℕ) :
    (Decision.Even.Open.stackOn s (.leaf m)).legs = nearFlat s ++ farFlat s := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    simp only [Decision.Even.Open.stackOn, CTree.legs, ih, nearFlat, farFlat, List.map_cons, List.flatten_cons,
      List.reverse_cons, List.map_append, List.map_nil, List.flatten_append, List.flatten_nil, List.append_nil,
      List.append_assoc]

theorem ghostFirst_stackOn_leaf (s : List (Word × List ℕ × List ℕ)) (m : ℕ) :
    (Decision.Even.Open.stackOn s (.leaf m)).ghostFirst = nearFlat s := by
  induction s with
  | nil => rfl
  | cons x s ih => simp only [Decision.Even.Open.stackOn, CTree.ghostFirst, ih, nearFlat, List.map_cons, List.flatten_cons]

theorem ghostSecond_stackOn_leaf (s : List (Word × List ℕ × List ℕ)) (m : ℕ) :
    (Decision.Even.Open.stackOn s (.leaf m)).ghostSecond = farFlat s := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    simp only [Decision.Even.Open.stackOn, CTree.ghostSecond, ih, farFlat, List.reverse_cons, List.map_append,
      List.map_cons, List.map_nil, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]

theorem cupInd_stackOn_leaf (s : List (Word × List ℕ × List ℕ)) (m : ℕ) (ℓ : ℕ → ℕ) :
    (Decision.Even.Open.stackOn s (.leaf m)).cupInd ℓ = joinVal (farFlat s) (nearFlat s).reverse ℓ := by
  unfold CTree.cupInd joinVal
  rw [ghostFirst_stackOn_leaf, ghostSecond_stackOn_leaf, List.map_reverse]

theorem nearFlat_stackLeft : ∀ (ps : List (Word × List ℕ × List ℕ)) (β : List (List ℕ × List ℕ)),
    ps.length = β.length → nearFlat (stackLeft ps β) = nearFlat ps
  | [], [], _ => rfl
  | x :: ps, g :: β, h => by
    have ih := nearFlat_stackLeft ps β (by simpa using h)
    simp only [nearFlat] at ih ⊢
    simp only [stackLeft, List.map_cons, List.flatten_cons, ih]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem farFlat_stackLeft : ∀ (ps : List (Word × List ℕ × List ℕ)) (β : List (List ℕ × List ℕ)),
    ps.length = β.length → farFlat (stackLeft ps β) = (β.map Prod.fst).reverse.flatten
  | [], [], _ => rfl
  | x :: ps, g :: β, h => by
    have ih := farFlat_stackLeft ps β (by simpa using h)
    simp only [farFlat] at ih ⊢
    simp only [stackLeft, List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil, ih]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem nearFlat_stackRight : ∀ (ps : List (Word × List ℕ × List ℕ)) (β : List (List ℕ × List ℕ)),
    ps.length = β.length → (nearFlat (stackRight ps β)).reverse = (β.map Prod.snd).reverse.flatten
  | [], [], _ => rfl
  | x :: ps, g :: β, h => by
    have ih := nearFlat_stackRight ps β (by simpa using h)
    simp only [nearFlat] at ih ⊢
    simp only [stackRight, List.map_cons, List.flatten_cons, List.reverse_append, ih, List.reverse_reverse,
      List.reverse_cons, List.map_append, List.map_nil, List.flatten_append, List.flatten_nil, List.append_nil]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem farFlat_stackRight : ∀ (ps : List (Word × List ℕ × List ℕ)) (β : List (List ℕ × List ℕ)),
    ps.length = β.length → farFlat (stackRight ps β) = farFlat ps
  | [], [], _ => rfl
  | x :: ps, g :: β, h => by
    have ih := farFlat_stackRight ps β (by simpa using h)
    simp only [farFlat] at ih ⊢
    simp only [stackRight, List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil, ih]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem nearFlat_withNear : ∀ (ps : List (Word × List ℕ × List ℕ)) (N : List (List ℕ)),
    ps.length = N.length → nearFlat (StripStack.withNear ps N) = N.flatten
  | [], [], _ => rfl
  | x :: ps, n :: N, h => by
    have ih := nearFlat_withNear ps N (by simpa using h)
    simp only [nearFlat] at ih ⊢
    simp only [StripStack.withNear, List.map_cons, List.flatten_cons, ih]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem farFlat_withNear : ∀ (ps : List (Word × List ℕ × List ℕ)) (N : List (List ℕ)),
    ps.length = N.length → farFlat (StripStack.withNear ps N) = farFlat ps
  | [], [], _ => rfl
  | x :: ps, n :: N, h => by
    have ih := farFlat_withNear ps N (by simpa using h)
    simp only [farFlat] at ih ⊢
    simp only [StripStack.withNear, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, ih]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem nearFlat_withFar : ∀ (ps : List (Word × List ℕ × List ℕ)) (F : List (List ℕ)),
    ps.length = F.length → nearFlat (StripStack.withFar ps F) = nearFlat ps
  | [], [], _ => rfl
  | x :: ps, f :: F, h => by
    have ih := nearFlat_withFar ps F (by simpa using h)
    simp only [nearFlat] at ih ⊢
    simp only [StripStack.withFar, List.map_cons, List.flatten_cons, ih]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem farFlat_withFar : ∀ (ps : List (Word × List ℕ × List ℕ)) (F : List (List ℕ)),
    ps.length = F.length → farFlat (StripStack.withFar ps F) = F.reverse.flatten
  | [], [], _ => rfl
  | x :: ps, f :: F, h => by
    have ih := farFlat_withFar ps F (by simpa using h)
    simp only [farFlat] at ih ⊢
    simp only [StripStack.withFar, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, ih]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem nearFlat_append (ps : List (Word × List ℕ × List ℕ)) (x : Word × List ℕ × List ℕ) :
    nearFlat (ps ++ [x]) = nearFlat ps ++ x.2.1 := by simp [nearFlat]

theorem farFlat_append (ps : List (Word × List ℕ × List ℕ)) (x : Word × List ℕ × List ℕ) :
    farFlat (ps ++ [x]) = x.2.2 ++ farFlat ps := by simp [farFlat]

theorem legs_stackOn_cv (ps : List (Word × List ℕ × List ℕ)) (t : CTree) :
    (Decision.Even.Open.stackOn ps t).legs = nearFlat ps ++ t.legs ++ farFlat ps := by
  induction ps with
  | nil => simp [Decision.Even.Open.stackOn, nearFlat, farFlat]
  | cons x ps ih =>
    simp only [Decision.Even.Open.stackOn, CTree.legs, ih, nearFlat, farFlat, List.map_cons, List.flatten_cons,
      List.reverse_cons, List.map_append, List.map_nil, List.flatten_append, List.flatten_nil, List.append_nil,
      List.append_assoc]


/-! ## Letters of sides -/

/-- The string of a stack, deepest strip first (the string of its cups). -/
def stackWordRev (ps : List (Word × List ℕ × List ℕ)) : Word := (ps.map Prod.fst).reverse.flatten

theorem stackLetters_near (L : ℕ → Letter) : ∀ ps : List (Word × List ℕ × List ℕ), StackLetters L ps →
    (nearFlat ps).reverse.map L = (stackWordRev ps).map flipLetter
  | [], _ => rfl
  | x :: ps, h => by
    have ih := stackLetters_near L ps fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := (h x List.mem_cons_self).1
    simp only [nearFlat, stackWordRev] at ih ⊢
    simp only [List.map_cons, List.flatten_cons, List.reverse_append, List.map_append, ih, List.reverse_cons,
      List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.map_reverse, hx,
      dualWord_eq_map_flip, List.reverse_reverse]

theorem stackLetters_far (L : ℕ → Letter) : ∀ ps : List (Word × List ℕ × List ℕ), StackLetters L ps →
    (farFlat ps).map L = stackWordRev ps
  | [], _ => rfl
  | x :: ps, h => by
    have ih := stackLetters_far L ps fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := (h x List.mem_cons_self).2
    simp only [farFlat, stackWordRev] at ih ⊢
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil, ih, hx]

theorem map_fst_stackLeft : ∀ (ps : List (Word × List ℕ × List ℕ)) (β : List (List ℕ × List ℕ)),
    ps.length = β.length → (stackLeft ps β).map Prod.fst = ps.map Prod.fst
  | [], [], _ => rfl
  | x :: ps, g :: β, h => by simp [stackLeft, map_fst_stackLeft ps β (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem map_fst_stackRight : ∀ (ps : List (Word × List ℕ × List ℕ)) (β : List (List ℕ × List ℕ)),
    ps.length = β.length → (stackRight ps β).map Prod.fst = ps.map Prod.fst
  | [], [], _ => rfl
  | x :: ps, g :: β, h => by simp [stackRight, map_fst_stackRight ps β (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem flatten_map_reverse_rev {α : Type} : ∀ L : List (List α),
    (L.map List.reverse).flatten = (L.reverse.flatten).reverse
  | [] => rfl
  | l :: L => by simp [flatten_map_reverse_rev L]

theorem dim_map_flip (dim : ℕ → ℕ) (w : Word) : (w.map flipLetter).map (fun l => dim l.1) = w.map fun l => dim l.1 := by
  simp [flipLetter, Function.comp_def]


theorem cupsVal_congr_cv : ∀ (cu : List (Word × List ℕ × List ℕ)) {ℓ₁ ℓ₂ : ℕ → ℕ},
    (∀ n ∈ cupLegs cu, ℓ₁ n = ℓ₂ n) → cupsVal cu ℓ₁ = cupsVal cu ℓ₂
  | [], _, _, _ => rfl
  | x :: cu, ℓ₁, ℓ₂, h => by
    have hm : ∀ n, n ∈ cupLegs (x :: cu) ↔ (n ∈ x.2.1 ∨ n ∈ x.2.2) ∨ n ∈ cupLegs cu := fun n => by
      simp only [cupLegs, List.flatMap_cons, List.mem_append]
    rw [cupsVal_cons', cupsVal_cons', cupsVal_congr_cv cu fun n hn => h n ((hm n).mpr (.inr hn))]
    congr 1
    unfold joinVal
    rw [List.map_congr_left fun n hn => h n ((hm n).mpr (.inl (.inl hn))),
      List.map_congr_left fun n hn => h n ((hm n).mpr (.inl (.inr hn)))]

theorem disj_of_nodup_flatten {L : List (List ℕ)} (h : L.flatten.Nodup) {i j : ℕ} (hij : i ≠ j)
    (hi : i < L.length) (hj : j < L.length) {n : ℕ} (h₁ : n ∈ L[i]) (h₂ : n ∈ L[j]) : False := by
  rw [List.nodup_flatten] at h
  have hp := List.pairwise_iff_getElem.mp h.2
  rcases Nat.lt_or_gt_of_ne hij with hl | hl
  · exact hp i j hi hj hl h₁ h₂
  · exact hp j i hj hi hl h₂ h₁

theorem nodup_of_nodup_flatten {L : List (List ℕ)} (h : L.flatten.Nodup) {i : ℕ} (hi : i < L.length) :
    L[i].Nodup := (List.nodup_flatten.mp h).1 _ (List.getElem_mem hi)

theorem map_rng_eq (L : ℕ → Letter) (dim : ℕ → ℕ) (l : List ℕ) :
    l.map (fun n => dim (L n).1) = (l.map L).map fun a => dim a.1 := by simp [Function.comp_def]

theorem getElem_of_map_eq {α β : Type} {f g : α → β} {l₁ l₂ : List α} (h : l₁.map f = l₂.map g) (j : ℕ)
    (h₁ : j < l₁.length) (h₂ : j < l₂.length) : f l₁[j] = g l₂[j] := by
  have := congrArg (fun l => l[j]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂, Option.map_some,
    Option.some.injEq] at this
  exact this

/-- **The two marks first among the children**: the two ghosts with the cups around them. -/
theorem dropV_first (L : ℕ → Letter) (dim : ℕ → ℕ) {ps : StripStack} {β γ : List (List ℕ × List ℕ)}
    {m₁ m₂ : ℕ} {ch₄ : List CTree} {cu₄ : List (Word × List ℕ × List ℕ)}
    (hb : List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
      gp.1.length = x.1.length ∧ gp.2.length = x.1.length) ps β)
    (hγ : List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
      gp.1.length = x.1.length ∧ gp.2.length = x.1.length) (stackRight ps β) γ)
    (hm₁ : m₁ = markOne ∨ m₁ = markTwo) (hm₂ : m₂ = markOne ∨ m₂ = markTwo)
    (hno : ch₄.filter (fun c => !c.isMarkChain) = ch₄)
    (hnd : ([nearFlat ps, farFlat ps, (β.map Prod.fst).reverse.flatten, (β.map Prod.snd).reverse.flatten,
      (γ.map Prod.fst).reverse.flatten, (γ.map Prod.snd).reverse.flatten, cupLegs cu₄]).flatten.Nodup)
    (hL : StackLetters L ps)
    (hcu : CupLetters L (cupBlock ps β :: cupBlock (stackRight ps β) γ :: cu₄)) :
    DropV L (fun n => dim (L n).1)
      (Decision.Even.Open.stackOn (stackLeft ps β) (.leaf m₁) ::
        Decision.Even.Open.stackOn (stackLeft (stackRight ps β) γ) (.leaf m₂) :: ch₄)
      (cupBlock ps β :: cupBlock (stackRight ps β) γ :: cu₄) cu₄ (nearFlat ps)
      ((γ.map fun g => g.2.reverse).flatten) [] := by
  set rng : ℕ → ℕ := fun n => dim (L n).1 with hrng
  have hlb : ps.length = β.length := hb.length_eq
  have hlr : (stackRight ps β).length = ps.length := stackRight_length_cv ps β hlb
  have hlg : (stackRight ps β).length = γ.length := hγ.length_eq
  set x₁ := nearFlat ps with hx₁
  set y₁ := (β.map Prod.fst).reverse.flatten with hy₁
  set z₁ := (β.map Prod.snd).reverse.flatten with hz₁
  set y₂ := (γ.map Prod.fst).reverse.flatten with hy₂
  set b := (γ.map Prod.snd).reverse.flatten with hbb
  set w := stackWordRev ps with hw
  have hB : (γ.map fun g => g.2.reverse).flatten = b.reverse := by
    rw [hbb, ← flatten_map_reverse_rev, List.map_map]; rfl
  -- the ghosts
  have hgl : ghostLegs (Decision.Even.Open.stackOn (stackLeft ps β) (.leaf m₁) ::
      Decision.Even.Open.stackOn (stackLeft (stackRight ps β) γ) (.leaf m₂) :: ch₄) =
      x₁ ++ y₁ ++ (z₁.reverse ++ y₂) := by
    have hc : ghostLegs ch₄ = [] := ghostLegs_nil_of hno
    have e : (Decision.Even.Open.stackOn (stackLeft ps β) (.leaf m₁) ::
        Decision.Even.Open.stackOn (stackLeft (stackRight ps β) γ) (.leaf m₂) :: ch₄) =
        [Decision.Even.Open.stackOn (stackLeft ps β) (.leaf m₁),
          Decision.Even.Open.stackOn (stackLeft (stackRight ps β) γ) (.leaf m₂)] ++ ch₄ := rfl
    rw [e, ghostLegs_append, hc, List.append_nil]
    simp only [ghostLegs, List.filter_cons, markChain_stackOn _ hm₁, markChain_stackOn _ hm₂, ↓reduceIte,
      List.filter_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, legs_stackOn_leaf_cv,
      nearFlat_stackLeft ps β hlb, farFlat_stackLeft ps β hlb,
      nearFlat_stackLeft (stackRight ps β) γ hlg, farFlat_stackLeft (stackRight ps β) γ hlg]
    have e₂ : nearFlat (stackRight ps β) = z₁.reverse := by
      rw [hz₁, ← nearFlat_stackRight ps β hlb, List.reverse_reverse]
    rw [e₂]
  have hgp : ∀ ℓ₁, ghostProd (Decision.Even.Open.stackOn (stackLeft ps β) (.leaf m₁) ::
      Decision.Even.Open.stackOn (stackLeft (stackRight ps β) γ) (.leaf m₂) :: ch₄) ℓ₁ =
      joinVal y₁ x₁.reverse ℓ₁ * joinVal y₂ z₁ ℓ₁ := by
    intro ℓ₁
    have e : (Decision.Even.Open.stackOn (stackLeft ps β) (.leaf m₁) ::
        Decision.Even.Open.stackOn (stackLeft (stackRight ps β) γ) (.leaf m₂) :: ch₄) =
        [Decision.Even.Open.stackOn (stackLeft ps β) (.leaf m₁),
          Decision.Even.Open.stackOn (stackLeft (stackRight ps β) γ) (.leaf m₂)] ++ ch₄ := rfl
    rw [e, ghostProd_append, ghostProd_one_of hno, mul_one]
    simp only [ghostProd, List.filter_cons, markChain_stackOn _ hm₁, markChain_stackOn _ hm₂, ↓reduceIte,
      List.filter_nil, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, cupInd_stackOn_leaf,
      nearFlat_stackLeft ps β hlb, farFlat_stackLeft ps β hlb,
      nearFlat_stackLeft (stackRight ps β) γ hlg, farFlat_stackLeft (stackRight ps β) γ hlg]
    rw [nearFlat_stackRight ps β hlb]
  -- the letters and the lengths
  have hLx : x₁.reverse.map L = w.map flipLetter := stackLetters_near L ps hL
  obtain ⟨hLy₁, hLz₁⟩ := hcu _ List.mem_cons_self
  obtain ⟨hLy₂, hLb⟩ := hcu _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hw₂ : (cupBlock (stackRight ps β) γ).1 = w := by
    show ((stackRight ps β).map Prod.fst).reverse.flatten = _
    rw [map_fst_stackRight ps β hlb]; rfl
  have hw₁ : (cupBlock ps β).1 = w := rfl
  simp only [cupBlock] at hLy₁ hLz₁ hLy₂ hLb hw₂
  rw [hw₂] at hLy₂ hLb
  change y₁.map L = w at hLy₁
  change z₁.map L = w.map flipLetter at hLz₁
  change y₂.map L = w at hLy₂
  change b.map L = w.map flipLetter at hLb
  have lx : x₁.length = b.length := by
    have := congrArg List.length hLx; have h' := congrArg List.length hLb; simp at this h'; omega
  have ly : y₁.length = b.length := by
    have := congrArg List.length hLy₁; have h' := congrArg List.length hLb; simp at this h'; omega
  have lz : z₁.reverse.length = b.length := by
    rw [List.length_reverse]
    have := congrArg List.length hLz₁; have h' := congrArg List.length hLb; simp at this h'; omega
  have ly₂ : y₂.length = b.length := by
    have := congrArg List.length hLy₂; have h' := congrArg List.length hLb; simp at this h'; omega
  have D : ∀ (l : List ℕ) (u : Word), l.map L = u → l.map rng = u.map fun a => dim a.1 := fun l u h => by
    rw [hrng, map_rng_eq, h]
  have Df : ∀ (l : List ℕ) (u : Word), l.map L = u.map flipLetter → l.map rng = u.map fun a => dim a.1 :=
    fun l u h => by rw [D l _ h, dim_map_flip]
  have rx : x₁.reverse.map rng = w.map fun a => dim a.1 := Df _ _ hLx
  have ry : y₁.map rng = w.map fun a => dim a.1 := D _ _ hLy₁
  have rz : z₁.map rng = w.map fun a => dim a.1 := Df _ _ hLz₁
  have ry₂ : y₂.map rng = w.map fun a => dim a.1 := D _ _ hLy₂
  have rb : b.map rng = w.map fun a => dim a.1 := Df _ _ hLb
  -- the names apart
  have seg : ∀ (i j : ℕ) (hi : i < 7) (hj : j < 7), i ≠ j → ∀ n,
      n ∈ [x₁, farFlat ps, y₁, z₁, y₂, b, cupLegs cu₄][i] → n ∈ [x₁, farFlat ps, y₁, z₁, y₂, b, cupLegs cu₄][j] →
      False := fun i j hi hj hij n h₁ h₂ => disj_of_nodup_flatten hnd hij (by simpa using hi) (by simpa using hj) h₁ h₂
  have ndg : (x₁ ++ y₁ ++ (z₁.reverse ++ y₂)).Nodup := by
    have n₀ := nodup_of_nodup_flatten hnd (i := 0) (by simp)
    have n₂ := nodup_of_nodup_flatten hnd (i := 2) (by simp)
    have n₃ := nodup_of_nodup_flatten hnd (i := 3) (by simp)
    have n₄ := nodup_of_nodup_flatten hnd (i := 4) (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at n₀ n₂ n₃ n₄
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨n₀, n₂, fun a ha c hc e => ?_⟩,
      List.nodup_append.mpr ⟨List.nodup_reverse.mpr n₃, n₄, fun a ha c hc e => ?_⟩, fun a ha c hc e => ?_⟩
    · subst e; exact seg 0 2 (by omega) (by omega) (by omega) a ha hc
    · subst e; exact seg 3 4 (by omega) (by omega) (by omega) a (List.mem_reverse.mp ha) hc
    · subst e
      rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp hc with hc | hc
      · exact seg 0 3 (by omega) (by omega) (by omega) a ha (List.mem_reverse.mp hc)
      · exact seg 0 4 (by omega) (by omega) (by omega) a ha hc
      · exact seg 2 3 (by omega) (by omega) (by omega) a ha (List.mem_reverse.mp hc)
      · exact seg 2 4 (by omega) (by omega) (by omega) a ha hc
  have hbg : ∀ n ∈ b, n ∉ x₁ ++ y₁ ++ (z₁.reverse ++ y₂) := by
    intro n hn h
    simp only [List.mem_append, List.mem_reverse] at h
    rcases h with (h | h) | (h | h)
    · exact seg 5 0 (by omega) (by omega) (by omega) n hn h
    · exact seg 5 2 (by omega) (by omega) (by omega) n hn h
    · exact seg 5 3 (by omega) (by omega) (by omega) n hn h
    · exact seg 5 4 (by omega) (by omega) (by omega) n hn h
  have hcug : ∀ n ∈ cupLegs cu₄, n ∉ x₁ ++ y₁ ++ (z₁.reverse ++ y₂) := by
    intro n hn h
    simp only [List.mem_append, List.mem_reverse] at h
    rcases h with (h | h) | (h | h)
    · exact seg 6 0 (by omega) (by omega) (by omega) n hn h
    · exact seg 6 2 (by omega) (by omega) (by omega) n hn h
    · exact seg 6 3 (by omega) (by omega) (by omega) n hn h
    · exact seg 6 4 (by omega) (by omega) (by omega) n hn h
  refine ⟨fun n hn => by rw [hgl]; exact List.mem_append_left _ (List.mem_append_left _ hn), ?_, ?_, ?_⟩
  · rw [hB, List.length_reverse]; exact lx
  · rw [hB, List.map_reverse, hLb, ← hLx, List.map_reverse, List.reverse_reverse]
  · intro ℓ G hran hG
    have hr₁ : x₁.reverse.map rng = y₁.map rng := rx.trans ry.symm
    have hr₂ : z₁.reverse.reverse.map rng = y₂.map rng := by rw [List.reverse_reverse, rz, ry₂]
    have hr₃ : y₁.reverse.map rng = z₁.reverse.map rng := by rw [List.map_reverse, List.map_reverse, ry, rz]
    have hm : b.reverse.map rng = x₁.map rng := by
      rw [List.map_reverse, rb, ← rx, List.map_reverse, List.reverse_reverse]
    have hrb : ∀ j (h : j < x₁.length), ℓ (b.reverse[j]'(by simp; omega)) < rng x₁[j] := by
      intro j h
      have hj : j < b.reverse.length := by simp; omega
      have h₁ := hran (b.reverse[j]) (by rw [hB]; exact List.mem_append_left _ (List.getElem_mem hj))
      rw [getElem_of_map_eq hm j hj h] at h₁
      exact h₁
    have hG' : ∀ ℓ₁ ℓ₂ : ℕ → ℕ, (∀ n, n ∉ y₁ ++ (z₁.reverse ++ y₂) → ℓ₁ n = ℓ₂ n) →
        cupsVal cu₄ ℓ₁ * G ℓ₁ = cupsVal cu₄ ℓ₂ * G ℓ₂ := by
      intro ℓ₁ ℓ₂ h
      congr 1
      · exact cupsVal_congr_cv cu₄ fun n hn => h n fun h' => hcug n hn (by
          simp only [List.mem_append] at h' ⊢; tauto)
      · refine hG ℓ₁ ℓ₂ fun n hn => h n fun h' => ?_
        rcases hn with hn | hn
        · rw [hgl] at hn
          exact hn (by simp only [List.mem_append] at h' ⊢; tauto)
        · simp only [List.mem_append, List.mem_reverse] at h'
          rcases h' with h' | h' | h'
          · exact seg 0 2 (by omega) (by omega) (by omega) n hn h'
          · exact seg 0 3 (by omega) (by omega) (by omega) n hn h'
          · exact seg 0 4 (by omega) (by omega) (by omega) n hn h'
    have hy := yank_first rng (x₁ := x₁) (y₁ := y₁) (x₂ := z₁.reverse) (y₂ := y₂) (b := b)
      (fun ℓ₁ => cupsVal cu₄ ℓ₁ * G ℓ₁) ℓ ndg hbg lx ly lz ly₂ hr₁ hr₂ hr₃ hrb hG'
    rw [hgl, hB]
    rw [sumVars_congr rng _ _ (fun ℓ₁ => joinVal y₁ x₁.reverse ℓ₁ * joinVal y₂ z₁.reverse.reverse ℓ₁ *
      (joinVal y₁ z₁.reverse.reverse ℓ₁ * joinVal y₂ b ℓ₁) * (cupsVal cu₄ ℓ₁ * G ℓ₁)) ℓ (fun ℓ₁ => by
        rw [hgp, cupsVal_cons', cupsVal_cons', List.reverse_reverse]
        simp only [cupBlock]
        ring), hy]
    congr 1
    exact cupsVal_congr_cv cu₄ fun n hn => by
      simp only [Function.comp]
      rw [renameLegs_of_not_mem _ fun h => hcug n hn (List.mem_append_left _ (List.mem_append_left _ h))]


/-- **The two marks last among the children**: the two ghosts with the cups before them. -/
theorem dropV_last (L : ℕ → Letter) (dim : ℕ → ℕ) {ps : StripStack} {β γ : List (List ℕ × List ℕ)}
    {m₁ m₂ : ℕ} {chd : List CTree} {cud : List (Word × List ℕ × List ℕ)}
    (hb : List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
      gp.1.length = x.1.length ∧ gp.2.length = x.1.length) ps β)
    (hγ : List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
      gp.1.length = x.1.length ∧ gp.2.length = x.1.length) (stackRight ps β) γ)
    (hm₁ : m₁ = markOne ∨ m₁ = markTwo) (hm₂ : m₂ = markOne ∨ m₂ = markTwo)
    (hno : chd.filter (fun c => !c.isMarkChain) = chd)
    (hnd : ([nearFlat ps, farFlat ps, (β.map Prod.fst).reverse.flatten, (β.map Prod.snd).reverse.flatten,
      (γ.map Prod.fst).reverse.flatten, (γ.map Prod.snd).reverse.flatten, cupLegs cud]).flatten.Nodup)
    (hL : StackLetters L ps)
    (hcu : CupLetters L (cud ++ cupBlock ps β :: [cupBlock (stackRight ps β) γ])) :
    DropV L (fun n => dim (L n).1)
      (chd ++ [Decision.Even.Open.stackOn (stackLeft (stackRight ps β) γ) (.leaf m₁),
        Decision.Even.Open.stackOn (stackRight (stackRight ps β) γ) (.leaf m₂)])
      (cud ++ cupBlock ps β :: [cupBlock (stackRight ps β) γ]) cud (farFlat ps)
      ((β.map Prod.fst).reverse.flatten) [] := by
  set rng : ℕ → ℕ := fun n => dim (L n).1 with hrng
  have hlb : ps.length = β.length := hb.length_eq
  have hlr : (stackRight ps β).length = ps.length := stackRight_length_cv ps β hlb
  have hlg : (stackRight ps β).length = γ.length := hγ.length_eq
  set a := (β.map Prod.fst).reverse.flatten with ha
  set z₁ := (β.map Prod.snd).reverse.flatten with hz₁
  set y₁ := (γ.map Prod.fst).reverse.flatten with hy₁
  set z₂ := (γ.map Prod.snd).reverse.flatten with hz₂
  set y₂ := farFlat ps with hy₂
  set w := stackWordRev ps with hw
  have e₁ : nearFlat (stackRight ps β) = z₁.reverse := by
    rw [hz₁, ← nearFlat_stackRight ps β hlb, List.reverse_reverse]
  have e₂ : nearFlat (stackRight (stackRight ps β) γ) = z₂.reverse := by
    rw [hz₂, ← nearFlat_stackRight (stackRight ps β) γ hlg, List.reverse_reverse]
  have e₃ : farFlat (stackRight (stackRight ps β) γ) = y₂ := by
    rw [farFlat_stackRight _ γ hlg, farFlat_stackRight ps β hlb]
  have eL : (chd ++ [Decision.Even.Open.stackOn (stackLeft (stackRight ps β) γ) (.leaf m₁),
      Decision.Even.Open.stackOn (stackRight (stackRight ps β) γ) (.leaf m₂)]).filter CTree.isMarkChain =
      [Decision.Even.Open.stackOn (stackLeft (stackRight ps β) γ) (.leaf m₁),
        Decision.Even.Open.stackOn (stackRight (stackRight ps β) γ) (.leaf m₂)] := by
    rw [List.filter_append]
    have h₀ : chd.filter CTree.isMarkChain = [] := by
      rw [List.filter_eq_nil_iff]
      intro c hc hm
      have : c ∈ chd.filter (fun c => !c.isMarkChain) := by rw [hno]; exact hc
      simp [hm] at this
    rw [h₀, List.nil_append, List.filter_cons, List.filter_cons, markChain_stackOn _ hm₁, markChain_stackOn _ hm₂]
    rfl
  have hgl : ghostLegs (chd ++ [Decision.Even.Open.stackOn (stackLeft (stackRight ps β) γ) (.leaf m₁),
      Decision.Even.Open.stackOn (stackRight (stackRight ps β) γ) (.leaf m₂)]) =
      z₁.reverse ++ y₁ ++ (z₂.reverse ++ y₂) := by
    unfold ghostLegs
    rw [eL]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, legs_stackOn_leaf_cv,
      nearFlat_stackLeft (stackRight ps β) γ hlg, farFlat_stackLeft (stackRight ps β) γ hlg, e₁, e₂, e₃]
    rfl
  have hgp : ∀ ℓ₁, ghostProd (chd ++ [Decision.Even.Open.stackOn (stackLeft (stackRight ps β) γ) (.leaf m₁),
      Decision.Even.Open.stackOn (stackRight (stackRight ps β) γ) (.leaf m₂)]) ℓ₁ =
      joinVal y₁ z₁.reverse.reverse ℓ₁ * joinVal y₂ z₂.reverse.reverse ℓ₁ := by
    intro ℓ₁
    unfold ghostProd
    rw [eL]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, cupInd_stackOn_leaf,
      nearFlat_stackLeft (stackRight ps β) γ hlg, farFlat_stackLeft (stackRight ps β) γ hlg, e₁, e₂, e₃]
    rfl
  -- the letters and the lengths
  have hLy₂ : y₂.map L = w := stackLetters_far L ps hL
  obtain ⟨hLa, hLz₁⟩ := hcu _ (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨hLy₁, hLz₂⟩ := hcu _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hw₂ : (cupBlock (stackRight ps β) γ).1 = w := by
    show ((stackRight ps β).map Prod.fst).reverse.flatten = _
    rw [map_fst_stackRight ps β hlb]; rfl
  simp only [cupBlock] at hLa hLz₁ hLy₁ hLz₂ hw₂
  rw [hw₂] at hLy₁ hLz₂
  change a.map L = w at hLa
  change z₁.map L = w.map flipLetter at hLz₁
  change y₁.map L = w at hLy₁
  change z₂.map L = w.map flipLetter at hLz₂
  have len : ∀ l : List ℕ, ∀ u : Word, l.map L = u → l.length = u.length := fun l u h => by
    rw [← h, List.length_map]
  have la := len _ _ hLa
  have lz₁ := len _ _ hLz₁
  have ly₁ := len _ _ hLy₁
  have lz₂ := len _ _ hLz₂
  have ly₂ := len _ _ hLy₂
  simp only [List.length_map] at lz₁ lz₂
  have D : ∀ (l : List ℕ) (u : Word), l.map L = u → l.map rng = u.map fun a => dim a.1 := fun l u h => by
    rw [hrng, map_rng_eq, h]
  have Df : ∀ (l : List ℕ) (u : Word), l.map L = u.map flipLetter → l.map rng = u.map fun a => dim a.1 :=
    fun l u h => by rw [D l _ h, dim_map_flip]
  have ra : a.map rng = w.map fun a => dim a.1 := D _ _ hLa
  have rz₁ : z₁.map rng = w.map fun a => dim a.1 := Df _ _ hLz₁
  have ry₁ : y₁.map rng = w.map fun a => dim a.1 := D _ _ hLy₁
  have rz₂ : z₂.map rng = w.map fun a => dim a.1 := Df _ _ hLz₂
  -- the names apart
  have seg : ∀ (i j : ℕ) (hi : i < 7) (hj : j < 7), i ≠ j → ∀ n,
      n ∈ [nearFlat ps, y₂, a, z₁, y₁, z₂, cupLegs cud][i] → n ∈ [nearFlat ps, y₂, a, z₁, y₁, z₂, cupLegs cud][j] →
      False := fun i j hi hj hij n h₁ h₂ => disj_of_nodup_flatten hnd hij (by simpa using hi) (by simpa using hj) h₁ h₂
  have nd : ∀ i (hi : i < 7), ([nearFlat ps, y₂, a, z₁, y₁, z₂, cupLegs cud][i]).Nodup := fun i hi =>
    nodup_of_nodup_flatten hnd (by simpa using hi)
  have ndg : (z₁.reverse ++ y₁ ++ (z₂.reverse ++ y₂)).Nodup := by
    have n₁ := nd 1 (by omega); have n₃ := nd 3 (by omega); have n₄ := nd 4 (by omega); have n₅ := nd 5 (by omega)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at n₁ n₃ n₄ n₅
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_reverse.mpr n₃, n₄, fun u hu v hv e => ?_⟩,
      List.nodup_append.mpr ⟨List.nodup_reverse.mpr n₅, n₁, fun u hu v hv e => ?_⟩, fun u hu v hv e => ?_⟩
    · subst e; exact seg 3 4 (by omega) (by omega) (by omega) u (List.mem_reverse.mp hu) hv
    · subst e; exact seg 5 1 (by omega) (by omega) (by omega) u (List.mem_reverse.mp hu) hv
    · subst e
      simp only [List.mem_append, List.mem_reverse] at hu hv
      rcases hu with hu | hu <;> rcases hv with hv | hv
      · exact seg 3 5 (by omega) (by omega) (by omega) u hu hv
      · exact seg 3 1 (by omega) (by omega) (by omega) u hu hv
      · exact seg 4 5 (by omega) (by omega) (by omega) u hu hv
      · exact seg 4 1 (by omega) (by omega) (by omega) u hu hv
  have hag : ∀ n ∈ a, n ∉ z₁.reverse ++ y₁ ++ (z₂.reverse ++ y₂) := by
    intro n hn h
    simp only [List.mem_append, List.mem_reverse] at h
    rcases h with (h | h) | (h | h)
    · exact seg 2 3 (by omega) (by omega) (by omega) n hn h
    · exact seg 2 4 (by omega) (by omega) (by omega) n hn h
    · exact seg 2 5 (by omega) (by omega) (by omega) n hn h
    · exact seg 2 1 (by omega) (by omega) (by omega) n hn h
  have hcug : ∀ n ∈ cupLegs cud, n ∉ z₁.reverse ++ y₁ ++ (z₂.reverse ++ y₂) := by
    intro n hn h
    simp only [List.mem_append, List.mem_reverse] at h
    rcases h with (h | h) | (h | h)
    · exact seg 6 3 (by omega) (by omega) (by omega) n hn h
    · exact seg 6 4 (by omega) (by omega) (by omega) n hn h
    · exact seg 6 5 (by omega) (by omega) (by omega) n hn h
    · exact seg 6 1 (by omega) (by omega) (by omega) n hn h
  refine ⟨fun n hn => by rw [hgl]; exact List.mem_append_right _ (List.mem_append_right _ hn), by omega,
    by rw [hLy₂, hLa], ?_⟩
  intro ℓ G hran hG
  have hr₁ : z₁.reverse.reverse.map rng = y₁.map rng := by rw [List.reverse_reverse, rz₁, ry₁]
  have hr₂ : z₂.reverse.reverse.map rng = y₂.map rng := by
    rw [List.reverse_reverse, rz₂, D _ _ hLy₂]
  have hra : ∀ j (h : j < z₁.reverse.length), ℓ (a.reverse[j]'(by simp at h ⊢; omega)) < rng z₁.reverse[j] := by
    intro j h
    have hj : j < a.reverse.length := by simp at h ⊢; omega
    have hm : a.reverse.map rng = z₁.reverse.map rng := by rw [List.map_reverse, List.map_reverse, ra, rz₁]
    have h₁ := hran (a.reverse[j]) (List.mem_append_left _ (List.mem_reverse.mp (List.getElem_mem hj)))
    have h₂ := getElem_of_map_eq hm j hj h
    rw [← h₂]
    exact h₁
  have hra₂ : ∀ j (h : j < z₂.reverse.length), ℓ (a.reverse[j]'(by simp at h ⊢; omega)) < rng z₂.reverse[j] := by
    intro j h
    have hj : j < a.reverse.length := by simp at h ⊢; omega
    have hm : a.reverse.map rng = z₂.reverse.map rng := by rw [List.map_reverse, List.map_reverse, ra, rz₂]
    have h₁ := hran (a.reverse[j]) (List.mem_append_left _ (List.mem_reverse.mp (List.getElem_mem hj)))
    have h₂ := getElem_of_map_eq hm j hj h
    rw [← h₂]
    exact h₁
  have hG' : ∀ ℓ₁ ℓ₂ : ℕ → ℕ, (∀ n, n ∉ z₁.reverse ++ y₁ ++ z₂.reverse → ℓ₁ n = ℓ₂ n) →
      cupsVal cud ℓ₁ * G ℓ₁ = cupsVal cud ℓ₂ * G ℓ₂ := by
    intro ℓ₁ ℓ₂ h
    congr 1
    · exact cupsVal_congr_cv cud fun n hn => h n fun h' => hcug n hn (by
        simp only [List.mem_append] at h' ⊢; tauto)
    · refine hG ℓ₁ ℓ₂ fun n hn => h n fun h' => ?_
      rcases hn with hn | hn
      · rw [hgl] at hn
        exact hn (by simp only [List.mem_append] at h' ⊢; tauto)
      · simp only [List.mem_append, List.mem_reverse] at h'
        rcases h' with (h' | h') | h'
        · exact seg 1 3 (by omega) (by omega) (by omega) n hn h'
        · exact seg 1 4 (by omega) (by omega) (by omega) n hn h'
        · exact seg 1 5 (by omega) (by omega) (by omega) n hn h'
  have hy := yank_last rng (a := a) (x₁ := z₁.reverse) (y₁ := y₁) (x₂ := z₂.reverse) (y₂ := y₂)
    (fun ℓ₁ => cupsVal cud ℓ₁ * G ℓ₁) ℓ ndg hag (by simp; omega) (by omega) (by simp; omega) (by omega)
    hr₁ hr₂ hra hra₂ hG'
  rw [hgl]
  rw [sumVars_congr rng _ _ (fun ℓ₁ => joinVal y₁ z₁.reverse.reverse ℓ₁ * joinVal y₂ z₂.reverse.reverse ℓ₁ *
    (joinVal a z₁.reverse.reverse ℓ₁ * joinVal y₁ z₂.reverse.reverse ℓ₁) * (cupsVal cud ℓ₁ * G ℓ₁)) ℓ (fun ℓ₁ => by
      rw [hgp, cupsVal_append', cupsVal_cons', cupsVal_cons', List.reverse_reverse, List.reverse_reverse]
      simp only [cupBlock, cupsVal, List.map_nil, List.prod_nil]
      ring), hy]
  congr 1
  exact cupsVal_congr_cv cud fun n hn => by
    simp only [Function.comp]
    rw [renameLegs_of_not_mem (A := y₂) a fun h => seg 6 1 (by omega) (by omega) (by omega) n hn h]
