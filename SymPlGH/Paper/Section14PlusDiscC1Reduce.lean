module

public import SymPlGH.Paper.Section14PlusDiscC1Codes

/-!
# The map of an arrangement from finitely many data (Lemma 14.50, in the proof of Lemma 14.36)

The map `Λ_𝐥` of an arrangement of a construction (C1) (`c1Map`) sees the fronts of its discs only through finitely
many data: at every tensor product the summand `c₁` found to the left of the numbered front on the right at the station
(or none), the right lift and the twist there, and the list passed to the left part; at a disc its port, its right
offset, its list and its twist; at a leg the leg with its labels and numbers. These data form a tree (`C1Red`), read off
the arrangement and its local labels (`c1Red`), and the map of the tree (`c1MapRedS`, with its number of discs) is the
map of the arrangement (`c1MapRedS_c1Red`). At bounds on the ports, the legs and the depth, the maps of the trees form a
finite set (`c1RedMaps_finite`), which contains the map of every bounded arrangement at all local labels
(`c1Map_mem_c1RedMaps`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The trees of the data -/

section Tree

/-- The data of a leg: the leg with its labels and the numbers of its front, the right offset, the list, the twist and
the station. -/
abbrev C1LegData {n : ℕ} (S : CouponSignature n) (G : Type) (readers : Fin n → ℕ) (H : Type) (nbl : ℕ) : Type :=
  Σ u v : List (Fin n), Σ E : Expr S u v,
    Expr.Labels G readers E × {tw : TSel readers // tw.letters = v} × H × G × H × Fin nbl

/-- **The tree of the data of an arrangement**: a disc with its port, right offset, list and twist; a leg with its
data; a tensor product with the ports of its parts, the right offset and the twist, the summand found to the left of the
numbered front on the right (or none) and the trees of its parts. -/
inductive C1Red {n : ℕ} (S : CouponSignature n) (G : Type) (readers : Fin n → ℕ) (H : Type) (nbl : ℕ) : Type where
  | disc (u : List (Fin n)) (ρ : H) (h : G) (s : H)
  | leg (x : C1LegData S G readers H nbl)
  | tensor (u u' : List (Fin n)) (ρ s : H) (o : Option (Fin nbl)) (r₁ r₂ : C1Red S G readers H nbl)

end Tree

section Lifted

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  (act : H → R.Perms → R.Perms)

/-- A multilinear map in some number of values. -/
abbrev C1Maps (M : MoritaLines R laws) : Type :=
  Σ k : ℕ, MultilinearMap (RingHom.id L.K) (fun _ : Fin k => M.PRow) M.PRow

/-- The map of a disc with its port, right offset, list and twist. -/
def c1DiscMapS (u : List (Fin n)) (ρ : H) (h : R.Perms) (s : H) : C1Maps M :=
  ⟨1, MultilinearMap.ofSubsingleton (RingHom.id L.K) M.PRow M.PRow (0 : Fin 1)
    (compPL (T.word u (leftLift T.σ u ρ))
      (ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ * s) ρ (Expr.id u) 1 h s)))⟩

/-- The map of a leg with its data, a constant. -/
def c1LegMapS (x : C1LegData S R.Perms readers H M.blocks) : C1Maps M :=
  ⟨0, MultilinearMap.constOfIsEmpty (RingHom.id L.K) _
    (ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ x.1 x.2.2.2.2.2.1 * x.2.2.2.2.2.2.2.1)
        x.2.2.2.2.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1)
      (T.selWord readers hreaders x.2.2.2.2.1.1 (leftLift T.σ x.2.1 x.2.2.2.2.2.1))
      (T.letters_selWord readers hreaders x.2.2.2.2.1.1 _ x.2.2.2.2.1.2) x.2.2.2.2.2.2.2.2)⟩

variable (hsize) in
/-- The map of a tensor product from the maps of its parts. -/
def c1CombS (u u' : List (Fin n)) (ρ s : H) (o : Option (Fin M.blocks)) (X Y : C1Maps M) : C1Maps M :=
  ⟨X.1 + Y.1,
    match o with
    | some c₁ =>
        (((tensPB hsize (T.word u (leftLift T.σ (u ++ u') ρ * s)) (T.word u' (leftLift T.σ u' ρ * s)) c₁).compr₂
            LinearMap.id |> TensorProduct.lift).compMultilinearMap (X.2.domCoprod Y.2)).domDomCongr finSumFinEquiv
    | none => 0⟩

/-- **The map of a tree of data**, with its number of discs. -/
def c1MapRedS : C1Red S R.Perms readers H M.blocks → C1Maps M
  | .disc u ρ h s => c1DiscMapS ML T mat A readers hreaders u ρ h s
  | .leg x => c1LegMapS ML T mat A readers hreaders x
  | .tensor u u' ρ s o r₁ r₂ => c1CombS hsize T u u' ρ s o (c1MapRedS r₁) (c1MapRedS r₂)

/-- **The tree of the data of an arrangement at its local labels** (as `c1Map`). -/
def c1Red : (ρ : H) → (h : R.Perms) → (s : H) → (c : Fin M.blocks) → {u v : List (Fin n)} → (F : C1Front S u v) →
    F.Local readers R.Perms → C1Red S R.Perms readers H M.blocks
  | ρ, h, s, _, _, _, .disc u _, _ => .disc u ρ h s
  | ρ, h, s, c, u, v, .leg E, lab => .leg ⟨u, v, E, lab.1, lab.2, ρ, h, s, c⟩
  | ρ, h, s, c, _, _, .tensor (u := u) (u' := u') (v' := v') F₁ F₂, lab =>
      .tensor u u' ρ s (M.leftOf (T.selWord readers hreaders (F₂.tsel lab.2.2) (leftLift T.σ v' ρ)) c)
        (c1Red (leftLift T.σ v' ρ) (F₂.topList lab.2.2 * act (nodeTwist T.σ u' v' ρ) h) (nodeTwist T.σ u' v' ρ * s)
          ((M.leftOf (T.selWord readers hreaders (F₂.tsel lab.2.2) (leftLift T.σ v' ρ)) c).getD c) F₁ lab.2.1)
        (c1Red ρ h s c F₂ lab.2.2)

variable (hsize) in
theorem c1CombS_congr (u u' : List (Fin n)) (ρ s : H) (o : Option (Fin M.blocks)) {a a' b b' : ℕ}
    {X : MultilinearMap (RingHom.id L.K) (fun _ : Fin a => M.PRow) M.PRow}
    {X' : MultilinearMap (RingHom.id L.K) (fun _ : Fin a' => M.PRow) M.PRow}
    {Y : MultilinearMap (RingHom.id L.K) (fun _ : Fin b => M.PRow) M.PRow}
    {Y' : MultilinearMap (RingHom.id L.K) (fun _ : Fin b' => M.PRow) M.PRow}
    (hX : (⟨a, X⟩ : C1Maps M) = ⟨a', X'⟩) (hY : (⟨b, Y⟩ : C1Maps M) = ⟨b', Y'⟩) :
    c1CombS hsize T u u' ρ s o ⟨a, X⟩ ⟨b, Y⟩ = c1CombS hsize T u u' ρ s o ⟨a', X'⟩ ⟨b', Y'⟩ := by
  cases hX; cases hY; rfl

/-- **The map of the tree of the data of an arrangement is the map of the arrangement**, with its number of discs. -/
theorem c1MapRedS_c1Red : ∀ (ρ : H) (h : R.Perms) (s : H) (c : Fin M.blocks) {u v : List (Fin n)}
    (F : C1Front S u v) (lab : F.Local readers R.Perms),
    c1MapRedS ML T mat A readers hreaders (c1Red T readers hreaders act ρ h s c F lab) =
      ⟨F.holes, c1Map ML T mat A readers hreaders act ρ h s c F lab⟩
  | _, _, _, _, _, _, .disc _ _, _ => rfl
  | _, _, _, _, _, _, .leg _, _ => rfl
  | ρ, h, s, c, _, _, .tensor (u := u) (u' := u') (v' := v') F₁ F₂, lab => by
      change c1CombS hsize T u u' ρ s _ (c1MapRedS ML T mat A readers hreaders (c1Red T readers hreaders act _ _ _ _ F₁ _))
        (c1MapRedS ML T mat A readers hreaders (c1Red T readers hreaders act ρ h s c F₂ lab.2.2)) = _
      rw [c1MapRedS_c1Red _ _ _ _ F₁, c1MapRedS_c1Red ρ h s c F₂]
      unfold c1CombS
      rw [c1Map]
      cases M.leftOf (T.selWord readers hreaders (F₂.tsel lab.2.2) (leftLift T.σ v' ρ)) c <;> rfl

/-! ## Finitely many maps at bounded arrangements -/

section Bounded

variable [Finite H] [Fintype R.Perms] (N : ℕ)

/-- **A bounded arrangement**: every port of a disc and of the parts of a tensor product of length at most `N`, every
leg a juxtaposition of identities on at most `N` words of length at most `N`. -/
def c1FrontBnd : {u v : List (Fin n)} → C1Front S u v → Prop
  | u, _, .disc _ _ => u.length ≤ N
  | u, v, .leg E => ∃ ws, IdWordsBnd N ws ∧
      (⟨u, v, E⟩ : Σ u v : List (Fin n), Expr S u v) = ⟨idW ws, idW ws, idE S ws⟩
  | _, _, .tensor (u := u) (u' := u') F₁ F₂ => u.length ≤ N ∧ u'.length ≤ N ∧ c1FrontBnd F₁ ∧ c1FrontBnd F₂

/-- The depth of an arrangement. -/
def c1FrontDepth : {u v : List (Fin n)} → C1Front S u v → ℕ
  | _, _, .disc _ _ => 0
  | _, _, .leg _ => 0
  | _, _, .tensor F₁ F₂ => max (c1FrontDepth F₁) (c1FrontDepth F₂) + 1

variable (S) in
/-- **The maps of the trees of bounded arrangements of depth at most `d`.** -/
def c1RedMaps : ℕ → Set (C1Maps M)
  | 0 => {X | ∃ (u : List (Fin n)) (ρ : H) (h : R.Perms) (s : H), u.length ≤ N ∧
          X = c1DiscMapS ML T mat A readers hreaders u ρ h s} ∪
        {X | ∃ (ws : List (List (Fin n))) (_ : IdWordsBnd N ws) (lab : Expr.Labels R.Perms readers (idE S ws))
          (tw : {tw : TSel readers // tw.letters = idW ws}) (ρ : H) (h : R.Perms) (s : H) (c : Fin M.blocks),
          X = c1LegMapS ML T mat A readers hreaders ⟨idW ws, idW ws, idE S ws, lab, tw, ρ, h, s, c⟩}
  | d + 1 => c1RedMaps d ∪ {X | ∃ (u u' : List (Fin n)) (ρ s : H) (o : Option (Fin M.blocks)) (Y Z : C1Maps M),
          u.length ≤ N ∧ u'.length ≤ N ∧ Y ∈ c1RedMaps d ∧ Z ∈ c1RedMaps d ∧ X = c1CombS hsize T u u' ρ s o Y Z}

omit [Finite H] [Fintype R.Perms] in
theorem c1RedMaps_mono {d d' : ℕ} (h : d ≤ d') :
    c1RedMaps ML T S mat A readers hreaders N d ⊆ c1RedMaps ML T S mat A readers hreaders N d' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans Set.subset_union_left

/-- **The maps of the trees of bounded arrangements of bounded depth form a finite set.** -/
theorem c1RedMaps_finite : ∀ d, (c1RedMaps ML T S mat A readers hreaders N d).Finite
  | 0 => by
      have hw := finite_words (Fin n) N
      have hi := finite_idWords (n := n) N
      refine Set.Finite.union ?_ ?_
      · refine (Set.finite_range fun x : {u : List (Fin n) // u.length ≤ N} × H × R.Perms × H =>
          c1DiscMapS ML T mat A readers hreaders x.1.1 x.2.1 x.2.2.1 x.2.2.2).subset ?_
        rintro X ⟨u, ρ, h, s, hu, rfl⟩
        exact ⟨(⟨u, hu⟩, ρ, h, s), rfl⟩
      · have : ∀ ws : {ws : List (List (Fin n)) // IdWordsBnd N ws},
            Finite (Expr.Labels R.Perms readers (idE S ws.1) × {tw : TSel readers // tw.letters = idW ws.1} ×
              H × R.Perms × H × Fin M.blocks) := fun ws => by
          have := finite_tselOf readers (idW ws.1)
          infer_instance
        refine (Set.finite_range fun x : (Σ ws : {ws : List (List (Fin n)) // IdWordsBnd N ws},
            Expr.Labels R.Perms readers (idE S ws.1) × {tw : TSel readers // tw.letters = idW ws.1} ×
              H × R.Perms × H × Fin M.blocks) =>
          c1LegMapS ML T mat A readers hreaders ⟨idW x.1.1, idW x.1.1, idE S x.1.1, x.2⟩).subset ?_
        rintro X ⟨ws, hws, lab, tw, ρ, h, s, c, rfl⟩
        exact ⟨⟨⟨ws, hws⟩, lab, tw, ρ, h, s, c⟩, rfl⟩
  | d + 1 => by
      have hw := finite_words (Fin n) N
      have hd := (c1RedMaps_finite d).to_subtype
      refine Set.Finite.union (c1RedMaps_finite d) ?_
      refine (Set.finite_range fun x : ({u : List (Fin n) // u.length ≤ N} × {u : List (Fin n) // u.length ≤ N} ×
          H × H × Option (Fin M.blocks)) × c1RedMaps ML T S mat A readers hreaders N d ×
            c1RedMaps ML T S mat A readers hreaders N d =>
        c1CombS hsize T x.1.1.1 x.1.2.1.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2.1.1 x.2.2.1).subset ?_
      rintro X ⟨u, u', ρ, s, o, Y, Z, hu, hu', hY, hZ, rfl⟩
      exact ⟨((⟨u, hu⟩, ⟨u', hu'⟩, ρ, s, o), ⟨Y, hY⟩, ⟨Z, hZ⟩), rfl⟩

omit [Finite H] [Fintype R.Perms] in
/-- **The map of a bounded arrangement at every local labels lies in the finite set** at its depth. -/
theorem c1Map_mem_c1RedMaps : ∀ (ρ : H) (h : R.Perms) (s : H) (c : Fin M.blocks) {u v : List (Fin n)}
    (F : C1Front S u v), c1FrontBnd N F → ∀ (lab : F.Local readers R.Perms),
    (⟨F.holes, c1Map ML T mat A readers hreaders act ρ h s c F lab⟩ : C1Maps M) ∈
      c1RedMaps ML T S mat A readers hreaders N (c1FrontDepth F)
  | ρ, h, s, c, _, _, .disc u _, hb, _ => Or.inl ⟨u, ρ, h, s, hb, rfl⟩
  | ρ, h, s, c, _, _, .leg E, hb, lab => by
      obtain ⟨ws, hws, he⟩ := hb
      cases he
      exact Or.inr ⟨ws, hws, lab.1, lab.2, ρ, h, s, c, rfl⟩
  | ρ, h, s, c, _, _, .tensor (u := u) (u' := u') (v' := v') F₁ F₂, hb, lab => by
      rw [← c1MapRedS_c1Red]
      refine Or.inr ⟨u, u', ρ, s, _, _, _, hb.1, hb.2.1, ?_, ?_, rfl⟩
      · rw [c1MapRedS_c1Red]
        exact c1RedMaps_mono ML T mat A readers hreaders N (le_max_left _ _)
          (c1Map_mem_c1RedMaps _ _ _ _ F₁ hb.2.2.1 _)
      · rw [c1MapRedS_c1Red]
        exact c1RedMaps_mono ML T mat A readers hreaders N (le_max_right _ _)
          (c1Map_mem_c1RedMaps _ _ _ _ F₂ hb.2.2.2 _)

end Bounded

end Lifted

end SymPlGH.Paper.Section14Record
