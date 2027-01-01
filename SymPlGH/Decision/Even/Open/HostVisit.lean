module

public import SymPlGH.Decision.Even.Open.VacStep
public import SymPlGH.Decision.Even.Open.WBCore
public import SymPlGH.Even.Direct.StripCat

/-!
# A strip on a corner stem visits the other leaves of its host

Theorem 14.10 (the remaining calculation uses `Σ_w j^W_{yw} Tr(Q_w D) = Tr_C(Q_y Γ_W(D))`; the
transferred host visit is expanded down to its leaves by Lemma 14.7): the strip of the word `W`
on the stem of a corner `Q` of a black face equals the host passage of `W` on the product of the other leaves of the
face (the trace duality at a corner, `trace_Qc_hostPassage`), and the host passage of a product is the chain of the
passages of its factors (`hostPassage_prod`): a fringe leaf takes the strip of `W` at its root
(`hostPassage_jLeaf`), a corner takes a strip of `W` on its stem (`hostPassage_corner`). In the open state the wire of
`W` runs from one visit to the next through the white face between them, where a cup joins the two sides
(`sumVars_visits`).

* `hostChain`, `hostPassage_prod`: the passage of a product of leaves.
* `hostPassage_corner`, `hostPassage_jLeaf`: the passage of one leaf.
* `visitLegs`, `visitCups`, `sumVars_visits`: the chain of visits read on named sides joined by cups.
* `stackWord`, `stackFirst`, `stackSecond`, `stackVal_bundle`: a stack of strips reads as one strip of the
  concatenated word (Section 14).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-! ### A stack of strips is one strip of the concatenated word -/

/-- The word of a stack read from its lowest strip (the strand crosses the deepest strip first). -/
def stackWord (ps : StripStack) : Word := (ps.map Prod.fst).reverse.flatten

/-- The first sides of a stack in contour order (outermost first). -/
def stackFirst (ps : StripStack) : List ℕ := (ps.map fun x => x.2.1).flatten

/-- The second sides of a stack in contour order (deepest first). -/
def stackSecond (ps : StripStack) : List ℕ := (ps.map fun x => x.2.2).reverse.flatten

/-- The word of a strip stack with a new top is the word of the rest followed by the top word. -/
theorem stackWord_cons (x : Word × List ℕ × List ℕ) (ps : StripStack) :
    stackWord (x :: ps) = stackWord ps ++ x.1 := by
  simp [stackWord, List.flatten_append]

/-- The first names of a strip stack with a new top are the top names followed by those of the
    rest. -/
theorem stackFirst_cons (x : Word × List ℕ × List ℕ) (ps : StripStack) :
    stackFirst (x :: ps) = x.2.1 ++ stackFirst ps := by
  simp [stackFirst]

/-- The second names of a strip stack with a new top are those of the rest followed by the top
    names. -/
theorem stackSecond_cons (x : Word × List ℕ × List ℕ) (ps : StripStack) :
    stackSecond (x :: ps) = stackSecond ps ++ x.2.2 := by
  simp [stackSecond, List.flatten_append]

/-- The first and second words of a strip stack have the length of its word when each entry does. -/
theorem stack_lengths : ∀ (ps : StripStack), (∀ x ∈ ps, x.2.1.length = x.1.length ∧ x.2.2.length = x.1.length) →
    (stackFirst ps).length = (stackWord ps).length ∧ (stackSecond ps).length = (stackWord ps).length
  | [], _ => by simp [stackFirst, stackSecond, stackWord]
  | x :: ps, hl => by
      have hx := hl x List.mem_cons_self
      have ih := stack_lengths ps fun y hy => hl y (List.mem_cons_of_mem x hy)
      rw [stackWord_cons, stackFirst_cons, stackSecond_cons]
      simp only [List.length_append]
      omega

/-- **A stack of strips is one strip of the concatenated word** (Section 14): the word read from the
deepest strip, the first sides read in contour order and reversed, the second sides in contour order. -/
theorem stackVal_bundle {K : StrandKit} (F : ℕ → ℂ) :
    ∀ (ps : StripStack), (∀ x ∈ ps, x.2.1.length = x.1.length ∧ x.2.2.length = x.1.length) →
      ∀ (p : ℕ), p < K.q → ∀ (ℓ : ℕ → ℕ), stackVal K ps F p ℓ =
        ∑ c : Fin K.q, wordBlock K.q K.pass (stackWord ps) p c.val ((stackFirst ps).map ℓ).reverse
          ((stackSecond ps).map ℓ) * F c.val
  | [], _, p, hp, ℓ => by
      simp only [stackVal, stackWord, stackFirst, stackSecond, List.map_nil, List.reverse_nil, List.flatten_nil,
        wordBlock]
      rw [Finset.sum_eq_single (⟨p, hp⟩ : Fin K.q) (fun c _ hc => by
        have : ¬ p = c.val := fun e => hc (Fin.ext e.symm)
        simp [this]) (by simp)]
      simp
  | x :: ps, hl, p, hp, ℓ => by
      have ih := stackVal_bundle (K := K) F ps (fun y hy => hl y (List.mem_cons_of_mem x hy))
      have hlen := stack_lengths ps fun y hy => hl y (List.mem_cons_of_mem x hy)
      simp only [stackVal]
      rw [Finset.sum_congr rfl fun i _ => by rw [ih i.val i.isLt ℓ]]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hf : ((stackFirst (x :: ps)).map ℓ).reverse =
          ((stackFirst ps).map ℓ).reverse ++ (x.2.1.map ℓ).reverse := by
        rw [stackFirst_cons, List.map_append, List.reverse_append]
      have hs : (stackSecond (x :: ps)).map ℓ = (stackSecond ps).map ℓ ++ x.2.2.map ℓ := by
        rw [stackSecond_cons, List.map_append]
      rw [stackWord_cons, hf, hs, wordBlock_append K.q K.pass x.1 p _ _ (stackWord ps) c.val _ _ c.isLt
        (by rw [List.length_reverse, List.length_map, hlen.1])
        (by rw [List.length_map, hlen.2]), Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring

/-! ### The host passage of a product of leaves -/

section Chain

variable {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHadamard) (hn : (n : ℂ) ≠ 0) {dim : ℕ → ℕ}
  {letters : List ℕ} {hL hR : Blocks ℂ} (ML : MagicBlocks dim letters n hL) (MR : MagicBlocks dim letters n hR)

variable (n) in
/-- **The chain of passages of a list of leaves**: the word enters at `t`, crosses the leaves in order, and leaves at
`s`, summed over the assignments between consecutive leaves. -/
def hostChain (dim : ℕ → ℕ) (W : Word) :
    List (List ℕ → List ℕ → Matrix (Fin n) (Fin n) ℂ) → List ℕ → List ℕ → Matrix (Fin n) (Fin n) ℂ
  | [], t, s => if t = s then 1 else 0
  | V :: Vs, t, s => sumOver dim W (fun m => V t m * hostChain dim W Vs m s)

include hH hn ML MR in
/-- **The host passage of a product of leaves** is the chain of their passages (Section 14). -/
theorem hostPassage_prod (W : Word) (old : MagicBlocks.OnWord letters W)
    (cube : WordCube dim n hL hR W (crossingEntry H) (crossingEntry H)) :
    ∀ (Ls : List (Matrix (Fin n) (Fin n) ℂ)) (t s : List ℕ), Valid dim W t → Valid dim W s →
      hostPassage dim H hL hR W t s Ls.prod =
        hostChain n dim W (Ls.map fun L => fun t' s' => hostPassage dim H hL hR W t' s' L) t s
  | [], t, s, vt, vs => by
      simp only [List.prod_nil, List.map_nil, hostChain]
      exact hostPassage_one hH hn ML MR old t s vt vs
  | L :: Ls, t, s, vt, vs => by
      simp only [List.prod_cons, List.map_cons, hostChain]
      rw [hostPassage_mul hH hn ML MR old cube t s vt vs]
      exact sumOver_congr' dim W fun m vm => by rw [hostPassage_prod W old cube Ls m s vm vs]

include hH hn ML MR in
/-- **The host passage of a corner** (Section 14): `Γ^W_{t s}(C_c) = Σ_z h^W_{z c}(t, s) C_z`, with the blocks of the
strand of the shore of the corner. -/
theorem hostPassage_corner (W : Word) (old : MagicBlocks.OnWord letters W) (t s : List ℕ) (vt : Valid dim W t)
    (vs : Valid dim W s) (sh : Bool) (c : Fin n) :
    hostPassage dim H hL hR W t s (corner H sh c) =
      ∑ z : Fin n, wordBlock n (if sh then hR else hL) W z.val c.val t s • corner H sh z := by
  cases sh
  · simp only [corner, Bool.false_eq_true, ↓reduceIte]
    exact hostPassage_rowProjection hH hn MR old t s vs c
  · simp only [corner, ↓reduceIte]
    exact hostPassage_columnProjection hH hn ML old t s vt c

include hH hn ML MR in
/-- **The host passage of a fringe leaf** (Section 14): the leaf with the strip of the word at its root. -/
theorem hostPassage_jLeaf (W : Word) (old : MagicBlocks.OnWord letters W) (t s : List ℕ) (vt : Valid dim W t)
    (vs : Valid dim W s) (sh : Bool) (T : ℕ → ℂ) :
    hostPassage dim H hL hR W t s (jLeaf H sh T) =
      jLeaf H sh (fun z => ∑ x : Fin n, wordBlock n (if sh then hR else hL) W z x.val t s * T x.val) := by
  simp only [jLeaf, map_sum, map_smul, hostPassage_corner hH hn ML MR W old t s vt vs sh, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun x _ => by rw [mul_comm]

end Chain

/-! ### Visits read on named sides joined by cups -/

/-- The new names of a chain of visits (each visit given by its first and second sides): at each gap the second side
of the earlier visit and the first side of the later one. -/
def visitLegs : List (List ℕ × List ℕ) → List ℕ
  | [] => []
  | [_] => []
  | v :: v' :: vs => v.2 ++ v'.1 ++ visitLegs (v' :: vs)

/-- The cups of a chain of visits: the second side of each visit joined to the first side of the next. -/
def visitCups : List (List ℕ × List ℕ) → (ℕ → ℕ) → ℂ
  | [], _ => 1
  | [_], _ => 1
  | v :: v' :: vs, ℓ => joinVal v.2 v'.1 ℓ * visitCups (v' :: vs) ℓ

/-- The product of the visits read on their named sides. -/
def visitProd {n : ℕ} : List (List ℕ → List ℕ → Matrix (Fin n) (Fin n) ℂ) → List (List ℕ × List ℕ) → (ℕ → ℕ) →
    Matrix (Fin n) (Fin n) ℂ
  | [], _, _ => 1
  | _ :: _, [], _ => 1
  | V :: Vs, v :: vs, ℓ => V (v.1.map ℓ) (v.2.map ℓ) * visitProd Vs vs ℓ

/-- The last element of a nonempty list is a member. -/
theorem getLastD_mem_of_ne_nil {α : Type} {l : List α} (a : α) (h : l ≠ []) : l.getLastD a ∈ l := by
  obtain ⟨x, l', rfl⟩ := List.exists_cons_of_ne_nil h
  rw [List.getLastD_cons]
  exact List.getLastD_mem_cons

section Visits

variable {n : ℕ} {dim : ℕ → ℕ} (W : Word) (ltr : ℕ → Letter)

/-- **The chain of visits on named sides** (for Theorem 14.10: the transferred host visit is expanded down to
its leaves):
summed over the indices of the names of the gaps against the cups, the trace of `A` times the product of the visits
read on their sides is the trace of `A` times the chain of passages from the first side of the first visit to the
second side of the last. The names of the gaps carry the dimensions of the word, are distinct and are not the end
names. -/
theorem sumVars_visits :
    ∀ (Vs : List (List ℕ → List ℕ → Matrix (Fin n) (Fin n) ℂ)) (vs : List (List ℕ × List ℕ))
      (A : Matrix (Fin n) (Fin n) ℂ) (ℓ : ℕ → ℕ),
      Vs.length = vs.length → vs ≠ [] → (visitLegs vs).Nodup →
      (∀ m ∈ visitLegs vs, m ∉ (vs.headD ([], [])).1 ∧ m ∉ (vs.getLastD ([], [])).2) →
      (∀ v ∈ vs, v.1.map (fun m => (ltr m).1) = W.map Prod.fst ∧ v.2.map (fun m => (ltr m).1) = W.map Prod.fst) →
      Valid dim W ((vs.getLastD ([], [])).2.map ℓ) →
      sumVars (fun m => dim (ltr m).1) (visitLegs vs)
          (fun ℓ' => Matrix.trace (A * visitProd Vs vs ℓ') * visitCups vs ℓ') ℓ =
        Matrix.trace (A * hostChain n dim W Vs ((vs.headD ([], [])).1.map ℓ) ((vs.getLastD ([], [])).2.map ℓ))
  | [], [], _, _, _, hne, _, _, _, _ => absurd rfl hne
  | [V], [v], A, ℓ, _, _, _, _, _, vs₁ => by
      simp only [visitLegs, visitCups, visitProd, sumVars, mul_one, List.headD_cons, List.getLastD_cons,
        List.getLastD_nil, hostChain] at vs₁ ⊢
      rw [← mat_mul_sumOver, trace_sumOver]
      have e : ∀ m, Matrix.trace (A * (V (v.1.map ℓ) m * if m = v.2.map ℓ then 1 else 0)) =
          (if v.2.map ℓ = m then 1 else 0) * Matrix.trace (A * V (v.1.map ℓ) m) := by
        intro m
        by_cases h : m = v.2.map ℓ
        · subst h; simp
        · simp [h, Ne.symm h]
      simp only [e]
      rw [MagicBlocks.sumOver_delta dim W _ vs₁]
  | V :: V' :: Vs, v :: v' :: vs, A, ℓ, hlen, _, hnd, hends, hdims, vs₁ => by
      have hlen' : Vs.length = vs.length := by simpa using hlen
      set G := visitLegs (v' :: vs) with hG
      have hlast : (v :: v' :: vs).getLastD ([], []) = (v' :: vs).getLastD ([], []) := by
        simp only [List.getLastD_cons]
      set lst := (v' :: vs).getLastD ([], []) with hlst
      rw [hlast] at hends vs₁ ⊢
      have hnd' : (v.2 ++ (v'.1 ++ G)).Nodup := by simpa [visitLegs, List.append_assoc] using hnd
      have nd₂ : v.2.Nodup := (List.nodup_append.mp hnd').1
      have ndG : G.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd').2.1).2.1
      have d₂₁ : ∀ m ∈ v.2, m ∉ v'.1 := fun m hm hm' =>
        (List.nodup_append.mp hnd').2.2 m hm m (List.mem_append_left _ hm') rfl
      have d₂G : ∀ m ∈ v.2, m ∉ G := fun m hm hm' =>
        (List.nodup_append.mp hnd').2.2 m hm m (List.mem_append_right _ hm') rfl
      have d₁G : ∀ m ∈ v'.1, m ∉ G := fun m hm hm' =>
        (List.nodup_append.mp (List.nodup_append.mp hnd').2.1).2.2 m hm m hm' rfl
      have hmem : ∀ m, m ∈ v.2 ∨ m ∈ v'.1 ∨ m ∈ G → m ∈ visitLegs (v :: v' :: vs) := by
        intro m hm
        simp only [visitLegs, List.mem_append]
        rcases hm with hm | hm | hm
        · exact .inl (.inl hm)
        · exact .inl (.inr hm)
        · exact .inr hm
      have hd : v.2.map (fun m => (ltr m).1) = W.map Prod.fst := (hdims v List.mem_cons_self).2
      have hd' : v'.1.map (fun m => (ltr m).1) = W.map Prod.fst :=
        (hdims v' (List.mem_cons_of_mem _ List.mem_cons_self)).1
      have lv : v.2.length = W.length := length_eq_of_dims ltr hd
      have lv' : v'.1.length = W.length := length_eq_of_dims ltr hd'
      -- the names of the first visit and of the end are not names of the later gaps
      have ht : ∀ ℓ' : ℕ → ℕ, (∀ m, m ∉ visitLegs (v :: v' :: vs) → ℓ' m = ℓ m) → v.1.map ℓ' = v.1.map ℓ :=
        fun ℓ' h' => List.map_congr_left fun m hm => h' m fun hm' => (hends m hm').1 hm
      have hs : ∀ ℓ' : ℕ → ℕ, (∀ m, m ∉ visitLegs (v :: v' :: vs) → ℓ' m = ℓ m) → lst.2.map ℓ' = lst.2.map ℓ :=
        fun ℓ' h' => List.map_congr_left fun m hm => h' m fun hm' => (hends m hm').2 hm
      -- the innermost sum, by induction
      have inner : ∀ ℓ₂ : ℕ → ℕ, (∀ m, m ∉ visitLegs (v :: v' :: vs) → ℓ₂ m = ℓ m) →
          sumVars (fun m => dim (ltr m).1) G (fun ℓ' =>
            Matrix.trace (A * visitProd (V :: V' :: Vs) (v :: v' :: vs) ℓ') * visitCups (v :: v' :: vs) ℓ') ℓ₂ =
            joinVal v.2 v'.1 ℓ₂ * Matrix.trace (A * V (v.1.map ℓ) (v.2.map ℓ₂) *
              hostChain n dim W (V' :: Vs) (v'.1.map ℓ₂) (lst.2.map ℓ)) := by
        intro ℓ₂ h₂
        have e : ∀ ℓ' : ℕ → ℕ, (∀ m, m ∉ G → ℓ' m = ℓ₂ m) →
            Matrix.trace (A * visitProd (V :: V' :: Vs) (v :: v' :: vs) ℓ') * visitCups (v :: v' :: vs) ℓ' =
              joinVal v.2 v'.1 ℓ₂ * (Matrix.trace ((A * V (v.1.map ℓ) (v.2.map ℓ₂)) *
                visitProd (V' :: Vs) (v' :: vs) ℓ') * visitCups (v' :: vs) ℓ') := by
          intro ℓ' h'
          have h₁ : v.1.map ℓ' = v.1.map ℓ := by
            rw [← ht ℓ₂ h₂]
            exact List.map_congr_left fun m hm => h' m fun hm' => (hends m (hmem m (.inr (.inr hm')))).1 hm
          have h₂' : v.2.map ℓ' = v.2.map ℓ₂ := List.map_congr_left fun m hm => h' m (d₂G m hm)
          have hj : joinVal v.2 v'.1 ℓ' = joinVal v.2 v'.1 ℓ₂ := by
            simp only [joinVal]
            rw [h₂', List.map_congr_left fun m hm => h' m (d₁G m hm)]
          simp only [visitProd, visitCups]
          rw [h₁, h₂', hj, Matrix.mul_assoc]
          ring
        rw [sumVars_congr_on _ G _ _ ℓ₂ fun ℓ' hv => e ℓ' hv.2, sumVars_mul_left]
        congr 1
        have ih := sumVars_visits (V' :: Vs) (v' :: vs) (A * V (v.1.map ℓ) (v.2.map ℓ₂)) ℓ₂ (by simpa using hlen')
          (List.cons_ne_nil _ _) ndG
          (fun m hm => ⟨fun hm' => d₁G m hm' hm, (hends m (hmem m (.inr (.inr hm)))).2⟩)
          (fun u hu => hdims u (List.mem_cons_of_mem _ hu))
          (by rw [hs ℓ₂ h₂]; exact vs₁)
        rw [ih, hs ℓ₂ h₂]
        rfl
      -- the two sums over the names of the first gap
      simp only [show visitLegs (v :: v' :: vs) = v.2 ++ (v'.1 ++ G) by simp [visitLegs, hG, List.append_assoc]]
      rw [sumVars_append]
      rw [sumVars_congr_on _ v.2 _ (fun ℓ₁ => sumVars (fun m => dim (ltr m).1) v'.1 (fun ℓ₂ => joinVal v.2 v'.1 ℓ₂ *
            Matrix.trace (A * V (v.1.map ℓ) (v.2.map ℓ₂) * hostChain n dim W (V' :: Vs) (v'.1.map ℓ₂) (lst.2.map ℓ)))
            ℓ₁) ℓ fun ℓ₁ hv₁ => by
        rw [sumVars_append]
        exact sumVars_congr_on _ v'.1 _ _ ℓ₁ fun ℓ₂ hv₂ => inner ℓ₂ fun m hm => by
          rw [hv₂.2 m (fun hm' => hm (hmem m (.inr (.inl hm')))), hv₁.2 m (fun hm' => hm (hmem m (.inl hm')))]]
      -- the middle sum: the cup reads the second side of the first visit
      have middle : ∀ ℓ₁ : ℕ → ℕ, Visits (fun m => dim (ltr m).1) v.2 ℓ ℓ₁ →
          sumVars (fun m => dim (ltr m).1) v'.1 (fun ℓ₂ => joinVal v.2 v'.1 ℓ₂ *
            Matrix.trace (A * V (v.1.map ℓ) (v.2.map ℓ₂) * hostChain n dim W (V' :: Vs) (v'.1.map ℓ₂) (lst.2.map ℓ)))
            ℓ₁ = Matrix.trace (A * V (v.1.map ℓ) (v.2.map ℓ₁) * hostChain n dim W (V' :: Vs) (v.2.map ℓ₁) (lst.2.map ℓ)) := by
        intro ℓ₁ hv₁
        rw [sumVars_eq_sumOver dim ltr v'.1, sumOver_eq_of_fst dim (v'.1.map ltr) W (by rw [List.map_map]; exact hd')]
        have e : ∀ u, Valid dim W u →
            joinVal v.2 v'.1 (assign ℓ₁ v'.1 u) * Matrix.trace (A * V (v.1.map ℓ) (v.2.map (assign ℓ₁ v'.1 u)) *
              hostChain n dim W (V' :: Vs) (v'.1.map (assign ℓ₁ v'.1 u)) (lst.2.map ℓ)) =
            (if v.2.map ℓ₁ = u then 1 else 0) *
              Matrix.trace (A * V (v.1.map ℓ) (v.2.map ℓ₁) * hostChain n dim W (V' :: Vs) u (lst.2.map ℓ)) := by
          intro u vu
          have hl : u.length = v'.1.length := by rw [← vu.length_eq, lv']
          have nd₁ : v'.1.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd').2.1).1
          have hu : v'.1.map (assign ℓ₁ v'.1 u) = u := map_assign ℓ₁ v'.1 u nd₁ hl
          have h₂ : v.2.map (assign ℓ₁ v'.1 u) = v.2.map ℓ₁ :=
            List.map_congr_left fun m hm => assign_of_not_mem ℓ₁ v'.1 u (d₂₁ m hm)
          simp only [joinVal, hu, h₂]
        rw [sumOver_congr dim W e]
        exact MagicBlocks.sumOver_delta dim W _ (valid_of_dims dim ltr ℓ₁ v.2 W hd hv₁.1) _
      rw [sumVars_congr_on _ v.2 _ _ ℓ middle]
      -- the outer sum: the second side of the first visit is the first assignment of the chain
      rw [sumVars_eq_sumOver dim ltr v.2, sumOver_eq_of_fst dim (v.2.map ltr) W (by rw [List.map_map]; exact hd)]
      simp only [List.headD_cons, hostChain]
      rw [← mat_mul_sumOver, trace_sumOver]
      refine sumOver_congr dim W fun m vm => ?_
      have hm : m.length = v.2.length := by rw [← vm.length_eq, lv]
      rw [map_assign ℓ v.2 m nd₂ hm, Matrix.mul_assoc]
  | [], _ :: _, _, _, hlen, _, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _, _, _, _ => by simp at hlen
  | [_], _ :: _ :: _, _, _, hlen, _, _, _, _, _ => by simp at hlen
  | _ :: _ :: _, [_], _, _, hlen, _, _, _, _, _ => by simp at hlen

end Visits

/-! ### The leaves of a host -/

/-- **A leaf of a host**: a fringe tree on a shore, or the corner of a name on a shore. -/
inductive HLeaf
  | fringe (s : Bool) (f : CTree)
  | corner (k : ℕ) (s : Bool)

/-- The matrix of a leaf at the colours `κ` and the indices `ℓ`. -/
def HLeaf.mat (Kt : OpenKit) : HLeaf → (ℕ → ℕ) → (ℕ → ℕ) → Matrix (Fin Kt.q) (Fin Kt.q) ℂ
  | .fringe s f, κ, ℓ => jLeaf Kt.H s (fun x => f.val (Kt.strand s) x κ ℓ)
  | .corner k s, κ, _ => cornerAt Kt s (κ k)

/-- The leaves of a host interval. -/
def fringeLeaves (fs : List (Bool × CTree)) : List HLeaf := fs.map fun f => .fringe f.1 f.2

/-- The leaves of the host of a list of darts: along each dart its fringes, then the corner at its end. -/
def Deco.hostLeaves {D : Type} (dc : Deco D) : List D → List HLeaf
  | [] => []
  | e :: L => fringeLeaves (dc.fringes e) ++ HLeaf.corner (dc.cname (dc.right e)) (dc.shore (dc.right e)) ::
      dc.hostLeaves L

/-- The fringe matrix is the product of the matrices of the fringe leaves. -/
theorem fringeMat_eq_leaves {Kt : OpenKit} (fs : List (Bool × CTree)) (κ ℓ : ℕ → ℕ) :
    fringeMat Kt fs κ ℓ = ((fringeLeaves fs).map fun h => h.mat Kt κ ℓ).prod := by
  simp only [fringeMat, fringeLeaves, List.map_map]
  rfl

/-- The host word of a list of darts is the product of the matrices of its host leaves. -/
theorem Deco.hostWord_eq_leaves {Kt : OpenKit} {D : Type} (dc : Deco D) (κ ℓ : ℕ → ℕ) :
    ∀ L : List D, dc.hostWord Kt L κ ℓ = ((dc.hostLeaves L).map fun h => h.mat Kt κ ℓ).prod
  | [] => by simp [Deco.hostWord, Deco.hostLeaves]
  | e :: L => by
      simp only [Deco.hostWord, List.map_cons, List.prod_cons] at *
      rw [show ((L.map fun e => fringeMat Kt (dc.fringes e) κ ℓ * cornerAt Kt (dc.shore (dc.right e))
          (κ (dc.cname (dc.right e)))).prod) = dc.hostWord Kt L κ ℓ from rfl, Deco.hostWord_eq_leaves dc κ ℓ L,
        fringeMat_eq_leaves]
      simp only [Deco.hostLeaves, List.map_append, List.map_cons, List.prod_append, List.prod_cons, HLeaf.mat,
        Matrix.mul_assoc]

/-! ### The visited leaves -/

/-- **A visited leaf**: the leaf with the two sides `(x, y)` of its visit by the word `W`. A fringe is replayed: it takes
the strip of `W` at its root, first side `x`, second side `y`. A corner keeps its name; its strip sits in the root tree
of its vertex. The visit enters at `x` reversed and leaves at `y`. -/
def HLeaf.visited (W : Word) : HLeaf × (List ℕ × List ℕ) → HLeaf
  | (.fringe s f, xy) => .fringe s (.strip W xy.1 xy.2 f)
  | (.corner k s, _) => .corner k s

/-- The names of the visit of a leaf: entering at `x` reversed, leaving at `y`. -/
def visitNames (hs : List (HLeaf × (List ℕ × List ℕ))) : List (List ℕ × List ℕ) :=
  hs.map fun h => (h.2.1.reverse, h.2.2)

/-- The corner names of a list of leaves. -/
def HLeaf.cornerNames : List HLeaf → List ℕ
  | [] => []
  | .corner k _ :: hs => k :: HLeaf.cornerNames hs
  | .fringe _ _ :: hs => HLeaf.cornerNames hs

/-- The blocks of the visits of the corners of a list of visited leaves, from the old colours `κ₁` to the new colours
`κ₂`, read on the sides of each visit. -/
def cornerBlocks (Kt : OpenKit) (W : Word) : List (HLeaf × (List ℕ × List ℕ)) → (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ) → ℂ
  | [], _, _, _ => 1
  | (.corner k s, xy) :: hs, κ₂, κ₁, ℓ =>
      wordBlock Kt.q (Kt.pass s) W (κ₂ k) (κ₁ k) (xy.1.reverse.map ℓ) (xy.2.map ℓ) * cornerBlocks Kt W hs κ₂ κ₁ ℓ
  | (.fringe _ _, _) :: hs, κ₂, κ₁, ℓ => cornerBlocks Kt W hs κ₂ κ₁ ℓ

/-- The corner names of a concatenation are the concatenation of the corner names. -/
theorem cornerNames_append (hs hs' : List HLeaf) :
    HLeaf.cornerNames (hs ++ hs') = HLeaf.cornerNames hs ++ HLeaf.cornerNames hs' := by
  induction hs with
  | nil => rfl
  | cons h hs ih => cases h <;> simp [HLeaf.cornerNames, ih]

/-- A visited leaf reads the colours only at its corner name. -/
theorem HLeaf.mat_visited_congr {Kt : OpenKit} (W : Word) (h : HLeaf × (List ℕ × List ℕ))
    (hl : ∀ s f, h.1 = .fringe s f → f.leaves = []) {κ κ' : ℕ → ℕ} (ℓ : ℕ → ℕ)
    (e : ∀ k ∈ HLeaf.cornerNames [h.1], κ k = κ' k) :
    (HLeaf.visited W h).mat Kt κ ℓ = (HLeaf.visited W h).mat Kt κ' ℓ := by
  obtain ⟨h₁, xy⟩ := h
  cases h₁ with
  | fringe s f =>
      simp only [HLeaf.visited, HLeaf.mat]
      congr 1
      funext x
      exact CTree.val_colours_of_leaves_nil _ (by simp [CTree.leaves, hl s f rfl]) _ _ _ _
  | corner k s =>
      simp only [HLeaf.visited, HLeaf.mat]
      rw [e k (by simp [HLeaf.cornerNames])]

/-- The blocks of the corners read the new colours only at the corner names. -/
theorem cornerBlocks_congr {Kt : OpenKit} (W : Word) (κ₁ ℓ : ℕ → ℕ) :
    ∀ (hs : List (HLeaf × (List ℕ × List ℕ))) {κa κb : ℕ → ℕ},
      (∀ k ∈ HLeaf.cornerNames (hs.map Prod.fst), κa k = κb k) →
        cornerBlocks Kt W hs κa κ₁ ℓ = cornerBlocks Kt W hs κb κ₁ ℓ
  | [], _, _, _ => rfl
  | (.fringe _ _, _) :: hs, _, _, h => by
      simp only [cornerBlocks]
      exact cornerBlocks_congr W κ₁ ℓ hs fun k hk => h k (by simpa [HLeaf.cornerNames] using hk)
  | (.corner k s, xy) :: hs, _, _, h => by
      simp only [cornerBlocks]
      rw [h k (by simp [HLeaf.cornerNames]),
        cornerBlocks_congr W κ₁ ℓ hs fun k' hk' => h k' (by simp [HLeaf.cornerNames, hk'])]

/-- The visited leaves read the new colours only at the corner names. -/
theorem visited_prod_congr {Kt : OpenKit} (W : Word) (ℓ : ℕ → ℕ) :
    ∀ (hs : List (HLeaf × (List ℕ × List ℕ))) {κa κb : ℕ → ℕ},
      (∀ h ∈ hs, ∀ s f, h.1 = .fringe s f → f.leaves = []) →
      (∀ k ∈ HLeaf.cornerNames (hs.map Prod.fst), κa k = κb k) →
        (hs.map fun h => (HLeaf.visited W h).mat Kt κa ℓ).prod = (hs.map fun h => (HLeaf.visited W h).mat Kt κb ℓ).prod
  | [], _, _, _, _ => rfl
  | h :: hs, κa, κb, hl, e => by
      simp only [List.map_cons, List.prod_cons]
      have e₁ : ∀ k ∈ HLeaf.cornerNames [h.1], κa k = κb k := fun k hk => e k (by
        obtain ⟨h₁, xy⟩ := h
        cases h₁ <;> simp_all [HLeaf.cornerNames])
      have e₂ : ∀ k ∈ HLeaf.cornerNames (hs.map Prod.fst), κa k = κb k := fun k hk => e k (by
        obtain ⟨h₁, xy⟩ := h
        cases h₁ <;> simp [HLeaf.cornerNames, hk])
      rw [HLeaf.mat_visited_congr W h (hl h List.mem_cons_self) ℓ e₁,
        visited_prod_congr W ℓ hs (fun h' hh => hl h' (List.mem_cons_of_mem _ hh)) e₂]

section Pass

variable {Kt : OpenKit} (hH : Kt.H.IsHadamard) (hn : (Kt.q : ℂ) ≠ 0) {letters : List ℕ}
  (ML : MagicBlocks Kt.dim letters Kt.q (Kt.pass false)) (MR : MagicBlocks Kt.dim letters Kt.q (Kt.pass true))

include hH hn ML MR in
/-- **The host passage of a product of leaves, read on the visits**: a fringe leaf becomes the replayed fringe; a corner
becomes the sum over its new colour of the block of its visit times the corner at the new colour. Inside a trace,
summed over the new colours of the corner names. -/
theorem trace_hostPassage_expand (W : Word) (old : MagicBlocks.OnWord letters W) (κ₁ ℓ ℓ' : ℕ → ℕ) :
    ∀ (hs : List (HLeaf × (List ℕ × List ℕ))) (A B : Matrix (Fin Kt.q) (Fin Kt.q) ℂ),
      (HLeaf.cornerNames (hs.map Prod.fst)).Nodup →
      (∀ h ∈ hs, ∀ k s, h.1 = .corner k s → κ₁ k < Kt.q) →
      (∀ h ∈ hs, ∀ s f, h.1 = .fringe s f → f.leaves = [] ∧ ∀ m ∈ f.legs, ℓ' m = ℓ m) →
      (∀ h ∈ hs, Valid Kt.dim W (h.2.1.reverse.map ℓ') ∧ Valid Kt.dim W (h.2.2.map ℓ')) →
      Matrix.trace (A * visitProd (hs.map fun h => fun t s =>
          hostPassage Kt.dim Kt.H (Kt.pass false) (Kt.pass true) W t s (h.1.mat Kt κ₁ ℓ)) (visitNames hs) ℓ' * B) =
        sumVars (fun _ => Kt.q) (HLeaf.cornerNames (hs.map Prod.fst)) (fun κ₂ =>
          cornerBlocks Kt W hs κ₂ κ₁ ℓ' *
            Matrix.trace (A * ((hs.map fun h => (HLeaf.visited W h).mat Kt κ₂ ℓ').prod) * B)) κ₁
  | [], A, B, _, _, _, _ => by
      simp [visitProd, visitNames, HLeaf.cornerNames, cornerBlocks, sumVars]
  | h :: hs, A, B, hnd, hc, hf, hv => by
      obtain ⟨h₁, xy⟩ := h
      have ih := trace_hostPassage_expand W old κ₁ ℓ ℓ' hs
      have hc' : ∀ h ∈ hs, ∀ k s, h.1 = .corner k s → κ₁ k < Kt.q := fun h hh => hc h (List.mem_cons_of_mem _ hh)
      have hf' : ∀ h ∈ hs, ∀ s f, h.1 = .fringe s f → f.leaves = [] ∧ ∀ m ∈ f.legs, ℓ' m = ℓ m :=
        fun h hh => hf h (List.mem_cons_of_mem _ hh)
      have hv' : ∀ h ∈ hs, Valid Kt.dim W (h.2.1.reverse.map ℓ') ∧ Valid Kt.dim W (h.2.2.map ℓ') :=
        fun h hh => hv h (List.mem_cons_of_mem _ hh)
      have hvh := hv (h₁, xy) List.mem_cons_self
      cases h₁ with
      | fringe s f =>
          have hnd' : (HLeaf.cornerNames (hs.map Prod.fst)).Nodup := by
            simpa [HLeaf.cornerNames] using hnd
          have hff := hf (.fringe s f, xy) List.mem_cons_self s f rfl
          have hpass : hostPassage Kt.dim Kt.H (Kt.pass false) (Kt.pass true) W (xy.1.reverse.map ℓ') (xy.2.map ℓ')
              ((HLeaf.fringe s f).mat Kt κ₁ ℓ) = (HLeaf.visited W (.fringe s f, xy)).mat Kt κ₁ ℓ' := by
            simp only [HLeaf.mat, HLeaf.visited]
            rw [hostPassage_jLeaf hH hn ML MR W old _ _ hvh.1 hvh.2 s]
            congr 1
            funext z
            simp only [CTree.val, List.map_reverse]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [CTree.val_congr_legs f c.val κ₁ fun m hm => (hff.2 m hm).symm]
            cases s <;> rfl
          simp only [List.map_cons, visitProd, visitNames] at ih ⊢
          rw [hpass, ← Matrix.mul_assoc, show (A * (HLeaf.visited W (.fringe s f, xy)).mat Kt κ₁ ℓ' *
              visitProd (hs.map fun h => fun t s =>
                hostPassage Kt.dim Kt.H (Kt.pass false) (Kt.pass true) W t s (h.1.mat Kt κ₁ ℓ))
                (hs.map fun h => (h.2.1.reverse, h.2.2)) ℓ' * B) =
              ((A * (HLeaf.visited W (.fringe s f, xy)).mat Kt κ₁ ℓ') *
                visitProd (hs.map fun h => fun t s =>
                  hostPassage Kt.dim Kt.H (Kt.pass false) (Kt.pass true) W t s (h.1.mat Kt κ₁ ℓ))
                  (hs.map fun h => (h.2.1.reverse, h.2.2)) ℓ' * B) by rfl]
          rw [ih _ B hnd' hc' hf' hv']
          simp only [HLeaf.cornerNames, cornerBlocks, List.prod_cons]
          refine sumVars_congr _ _ _ _ _ fun κ₂ => ?_
          rw [HLeaf.mat_visited_congr W (.fringe s f, xy) (fun s' f' e => by
            cases e; exact hff.1) ℓ' (κ := κ₁) (κ' := κ₂) (by simp [HLeaf.cornerNames]), Matrix.mul_assoc A]
      | corner k s =>
          have hk : k ∉ HLeaf.cornerNames (hs.map Prod.fst) := by
            simp only [List.map_cons, HLeaf.cornerNames, List.nodup_cons] at hnd; exact hnd.1
          have hnd' : (HLeaf.cornerNames (hs.map Prod.fst)).Nodup := by
            simp only [List.map_cons, HLeaf.cornerNames, List.nodup_cons] at hnd; exact hnd.2
          have hkq : κ₁ k < Kt.q := hc (.corner k s, xy) List.mem_cons_self k s rfl
          have hpass : hostPassage Kt.dim Kt.H (Kt.pass false) (Kt.pass true) W (xy.1.reverse.map ℓ') (xy.2.map ℓ')
              ((HLeaf.corner k s).mat Kt κ₁ ℓ) =
              ∑ z : Fin Kt.q, wordBlock Kt.q (Kt.pass s) W z.val (κ₁ k) (xy.1.reverse.map ℓ') (xy.2.map ℓ') •
                corner Kt.H s z := by
            simp only [HLeaf.mat]
            rw [cornerAt_of_lt s hkq, hostPassage_corner hH hn ML MR W old _ _ hvh.1 hvh.2 s]
            cases s <;> rfl
          simp only [List.map_cons, visitProd, visitNames] at ih ⊢
          rw [hpass, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum]
          simp only [HLeaf.cornerNames, sumVars, cornerBlocks]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
            ← Matrix.mul_assoc A (corner Kt.H s z), ih _ B hnd' hc' hf' hv', ← sumVars_mul_left]
          rw [sumVars_base_congr (fun _ => Kt.q) [k] _ ?_ _ κ₁ (Function.update κ₁ k z.val)
            (fun m hm => by simp only [List.mem_singleton]; exact fun e => hk (e ▸ hm))
            (fun m hm => by
              have : m ≠ k := by simpa using hm
              rw [Function.update_of_ne this])]
          · refine sumVars_congr_on _ _ _ _ _ fun κ₂ hκ₂ => ?_
            have hκk : κ₂ k = z.val := by rw [hκ₂.2 k hk, Function.update_self]
            simp only [List.prod_cons, HLeaf.visited, HLeaf.mat, hκk]
            rw [cornerAt_of_lt s z.isLt]
            simp only [Fin.eta, Matrix.mul_assoc]
            ring
          · intro κa κb hab
            have e : ∀ m ∈ HLeaf.cornerNames (hs.map Prod.fst), κa m = κb m := fun m hm =>
              hab m (by simp only [List.mem_singleton]; exact fun e' => hk (e' ▸ hm))
            rw [cornerBlocks_congr W κ₁ ℓ' hs e,
              visited_prod_congr W ℓ' hs (fun h hh s f e' => (hf' h hh s f e').1) e]

end Pass

/-! ### The trace duality at a corner, read on the visits -/

section Core

variable {Kt : OpenKit} (hH : Kt.H.IsHadamard) (hn : (Kt.q : ℂ) ≠ 0) {letters : List ℕ}
  (ML : MagicBlocks Kt.dim letters Kt.q (Kt.pass false)) (MR : MagicBlocks Kt.dim letters Kt.q (Kt.pass true))
  (ltr : ℕ → Letter)

include hH hn ML MR in
/-- **The host passage of the leaves of a host, read on the visits** (for Theorem 14.10: the transferred host visit
is expanded down to its leaves by Lemma 14.7): inside a trace, the host passage of the word `W` through the product
of the leaves, from
the first side of the first visit to the second side of the last, is the sum over the names of the gaps (joined by
cups) and over the new colours of the corners of the blocks of the corners times the trace of the visited leaves. -/
theorem trace_hostPassage_visits (W : Word) (old : MagicBlocks.OnWord letters W)
    (cube : WordCube Kt.dim Kt.q (Kt.pass false) (Kt.pass true) W (crossingEntry Kt.H) (crossingEntry Kt.H))
    (A : Matrix (Fin Kt.q) (Fin Kt.q) ℂ) (hs : List (HLeaf × (List ℕ × List ℕ))) (κ₁ ℓ : ℕ → ℕ)
    (hne : hs ≠ []) (hnd : (visitLegs (visitNames hs)).Nodup)
    (hends : ∀ m ∈ visitLegs (visitNames hs),
      m ∉ ((visitNames hs).headD ([], [])).1 ∧ m ∉ ((visitNames hs).getLastD ([], [])).2)
    (hdims : ∀ h ∈ hs, h.2.1.map (fun m => (ltr m).1) = (W.map Prod.fst).reverse ∧
      h.2.2.map (fun m => (ltr m).1) = W.map Prod.fst)
    (hrange : ∀ h ∈ hs, ∀ m, (m ∈ h.2.1 ∨ m ∈ h.2.2) → m ∉ visitLegs (visitNames hs) →
      ℓ m < Kt.dim (ltr m).1)
    (hcn : (HLeaf.cornerNames (hs.map Prod.fst)).Nodup)
    (hc : ∀ h ∈ hs, ∀ k s, h.1 = .corner k s → κ₁ k < Kt.q)
    (hf : ∀ h ∈ hs, ∀ s f, h.1 = .fringe s f → f.leaves = [] ∧ ∀ m ∈ f.legs, m ∉ visitLegs (visitNames hs)) :
    Matrix.trace (A * hostPassage Kt.dim Kt.H (Kt.pass false) (Kt.pass true) W
        (((visitNames hs).headD ([], [])).1.map ℓ) (((visitNames hs).getLastD ([], [])).2.map ℓ)
        ((hs.map fun h => h.1.mat Kt κ₁ ℓ).prod)) =
      sumVars (fun m => Kt.dim (ltr m).1) (visitLegs (visitNames hs)) (fun ℓ' =>
        sumVars (fun _ => Kt.q) (HLeaf.cornerNames (hs.map Prod.fst)) (fun κ₂ =>
          cornerBlocks Kt W hs κ₂ κ₁ ℓ' *
            Matrix.trace (A * (hs.map fun h => (HLeaf.visited W h).mat Kt κ₂ ℓ').prod)) κ₁ *
          visitCups (visitNames hs) ℓ') ℓ := by
  have hdv : ∀ v ∈ visitNames hs, v.1.map (fun m => (ltr m).1) = W.map Prod.fst ∧
      v.2.map (fun m => (ltr m).1) = W.map Prod.fst := by
    intro v hv
    simp only [visitNames, List.mem_map] at hv
    obtain ⟨h, hh, rfl⟩ := hv
    refine ⟨?_, (hdims h hh).2⟩
    rw [List.map_reverse, (hdims h hh).1, List.reverse_reverse]
  have hlen : (hs.map fun h => fun t s =>
      hostPassage Kt.dim Kt.H (Kt.pass false) (Kt.pass true) W t s (h.1.mat Kt κ₁ ℓ)).length =
      (visitNames hs).length := by simp [visitNames]
  have hne' : visitNames hs ≠ [] := by simpa [visitNames] using hne
  -- the validity of the sides at the indices of the names of the gaps
  have hvalid : ∀ ℓ' : ℕ → ℕ, Visits (fun m => Kt.dim (ltr m).1) (visitLegs (visitNames hs)) ℓ ℓ' →
      ∀ h ∈ hs, Valid Kt.dim W (h.2.1.reverse.map ℓ') ∧ Valid Kt.dim W (h.2.2.map ℓ') := by
    intro ℓ' hv' h hh
    have r : ∀ m, (m ∈ h.2.1 ∨ m ∈ h.2.2) → ℓ' m < Kt.dim (ltr m).1 := by
      intro m hm
      by_cases hg : m ∈ visitLegs (visitNames hs)
      · exact hv'.1 m hg
      · rw [hv'.2 m hg]
        exact hrange h hh m hm hg
    refine ⟨?_, valid_of_dims Kt.dim ltr ℓ' _ W (hdims h hh).2 fun m hm => r m (.inr hm)⟩
    rw [List.map_reverse]
    exact valid_reverse_of_dims Kt.dim ltr ℓ' _ W (hdims h hh).1 fun m hm => r m (.inl hm)
  have hlast : Valid Kt.dim W (((visitNames hs).getLastD ([], [])).2.map ℓ) := by
    have hm : (visitNames hs).getLastD ([], []) ∈ visitNames hs := getLastD_mem_of_ne_nil _ hne'
    obtain ⟨h, hh, he⟩ := List.mem_map.mp hm
    rw [← he]
    refine valid_of_dims Kt.dim ltr ℓ _ W (hdims h hh).2 fun m hm => hrange h hh m (.inr hm) fun hg => ?_
    have := (hends m hg).2
    rw [← he] at this
    exact this hm
  have hhead : Valid Kt.dim W (((visitNames hs).headD ([], [])).1.map ℓ) := by
    obtain ⟨h, hs', rfl⟩ : ∃ h hs', hs = h :: hs' := List.exists_cons_of_ne_nil hne
    simp only [visitNames, List.map_cons, List.headD_cons, List.map_reverse] at hends ⊢
    refine valid_reverse_of_dims Kt.dim ltr ℓ _ W (hdims h List.mem_cons_self).1
      fun m hm => hrange h List.mem_cons_self m (.inl hm) fun hg => ?_
    exact (hends m hg).1 (List.mem_reverse.mpr hm)
  rw [hostPassage_prod (H := Kt.H) hH hn ML MR W old cube _ _ _ hhead hlast, List.map_map]
  rw [← sumVars_visits W ltr _ (visitNames hs) A ℓ (by simp [visitNames]) hne' hnd hends hdv hlast]
  refine sumVars_congr_on _ _ _ _ ℓ fun ℓ' hv' => ?_
  congr 1
  have e := trace_hostPassage_expand hH hn ML MR W old κ₁ ℓ ℓ' hs A 1 hcn hc
    (fun h hh s f hf' => ⟨(hf h hh s f hf').1, fun m hm => hv'.2 m ((hf h hh s f hf').2 m hm)⟩)
    (hvalid ℓ' hv')
  simp only [Matrix.mul_one] at e
  rw [← e]
  rfl

end Core

end SymPlGH.Decision.Even.Open
