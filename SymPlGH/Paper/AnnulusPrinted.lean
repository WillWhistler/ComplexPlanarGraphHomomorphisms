module

public import SymPlGH.Paper.Averaging.AnnulusTerminals
public import SymPlGH.Paper.Averaging.LimitAlgebra

@[expose] public section

attribute [local simp] Function.swap

/-!
# The averaging annulus of any gadget (Lemma 28.2(iv))

The averaging annulus of a gadget `G` with two terminals on the left, its first terminal at `w`
and its second at `z`, asks nothing of the degrees of `w` and `z`: its two new terminals have the
degree `ℓ` of the period, every new inner vertex other than `w` and `z` is neutral, and `w`
(respectively `z`) is neutral if the corresponding terminal of `G` is; the annulus is connected
if `G` is, and its value is the annulus of the value of `G` (`exists_annulus_graph_free`). If the
value of `G` is constant on pairs of twin classes, the value of the annulus, on twin classes, is
`annConst` (not zero) times `Φ` of it, and with the terminals of `G` exchanged it is the same
multiple of `Φ(Fᵀ) = Φ(F)ᵀ` (`lemma_28_2_iv`).

The new inner vertices `w` and `z` are exempted from neutrality only when the corresponding
terminal of `G` is not neutral: the exempt vertices are indexed by the terminals `i` of `G` with
`ℓ ∤ deg i`.
-/

noncomputable section

namespace SymPlGH.Paper.AnnulusFree

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Hardness.Sorted.PumpOne
open SymPlGH.Paper.AnnulusTerminals SymPlGH.Algorithm.Pfaffian
open scoped BigOperators Classical Matrix

section Generic

variable {L R K : Type} [Fintype L] [Fintype R] [Field K] {B : Matrix L R K} {κ : Prop} {ℓ : ℕ}

section Seam

open SymPlGH.Paper

variable {a b c : ℕ} {V W E F : Type}

theorem neutral_seam_free [Fintype E] [Fintype F] {Old₁ Old₂ : Type}
    (G : MultiGraph (Fin (a + b) ⊕ V) E) (H : MultiGraph (Fin (c + b) ⊕ W) F)
    (hG : Neutral G ℓ Old₁) (hH : Neutral H ℓ Old₂) (S : Fin b → Prop)
    (hS : ∀ j, ¬ S j → ℓ ∣ G.degree (.inl (Fin.natAdd a j)) + H.degree (.inl (Fin.natAdd c j))) :
    Neutral (seamGraph G H) ℓ ((Old₁ ⊕ Old₂) ⊕ {j // S j}) := by
  obtain ⟨e₁, i₁, h₁⟩ := hG
  obtain ⟨e₂, i₂, h₂⟩ := hH
  let emb : (Old₁ ⊕ Old₂) ⊕ {j // S j} → Fin b ⊕ (V ⊕ W) :=
    Sum.elim (fun o => Sum.inr (Sum.elim (fun o₁ => Sum.inl (e₁ o₁)) (fun o₂ => Sum.inr (e₂ o₂)) o))
      (fun j => Sum.inl j.1)
  refine ⟨emb, ?_, ?_⟩
  · intro x y h
    rcases x with (o | o) | ⟨j, hj⟩ <;> rcases y with (o' | o') | ⟨j', hj'⟩ <;>
      simp only [emb, Sum.elim_inl, Sum.elim_inr, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq] at h
    · rw [i₁ h]
    · rw [i₂ h]
    · subst h; rfl
  · rintro (j | (v | w))
    · by_cases hj : S j
      · right; exact ⟨.inr ⟨j, hj⟩, rfl⟩
      · left; rw [degree_seam_shared]; exact hS j hj
    · rcases h₁ v with h | ⟨o, rfl⟩
      · left; rw [degree_seam_innerLeft]; exact h
      · right; exact ⟨.inl (.inl o), rfl⟩
    · rcases h₂ w with h | ⟨o, rfl⟩
      · left; rw [degree_seam_innerRight]; exact h
      · right; exact ⟨.inl (.inr o), rfl⟩

/-- The seam join, the shared marks that are not neutral being exempted. -/
theorem et_joinSeam_free {u : Fin (a + b) → Fin 2} {v : Fin (c + b) → Fin 2}
    (matched : ∀ j : Fin b, u (Fin.natAdd a j) = v (Fin.natAdd c j)) (hb : 0 < b) (hac : 0 < a + c)
    {dG : Fin (a + b) → ℕ} {dH : Fin (c + b) → ℕ} {Old₁ Old₂ : Type} (S : Fin b → Prop)
    (shared : ∀ j : Fin b, ¬ S j → ℓ ∣ dG (Fin.natAdd a j) + dH (Fin.natAdd c j))
    {f : (Fin (a + b) → L ⊕ R) → K} {g : (Fin (c + b) → L ⊕ R) → K}
    (hf : f ∈ ET B κ ℓ Old₁ u dG fun _ _ => True) (hg : g ∈ ET B κ ℓ Old₂ v dH fun _ _ => True) :
    boundarySeamContraction f g ∈ ET B κ ℓ ((Old₁ ⊕ Old₂) ⊕ {j // S j}) (boundarySeamWord u v)
      (Fin.append (fun i => dG (Fin.castAdd b i)) (fun j => dH (Fin.castAdd b j.rev)))
      fun _ _ => True := by
  obtain ⟨V, E, _, _, G, ⟨D⟩, hdG, hLG, hNG, sG, rfl⟩ := hf
  obtain ⟨W, F, _, _, H, ⟨T⟩, hdH, hLH, hNH, sH, rfl⟩ := hg
  refine ET.congr (et_joinSeam_raw matched G D sG H T sH
    (fun hκ => linked_seam_total hb hac G H (hLG hκ) (hLH hκ))
    (neutral_seam_free G H hNG hNH S fun j hj => by rw [hdG, hdH]; exact shared j hj))
    (fun k => ?_) (fun _ _ h => h)
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp only [Fin.append_left, hdG]
  · simp only [Fin.append_right, hdH]

end Seam

variable {Old : Type}

/-- **The box** of a connected two-mark piece, without neutrality of its marks: the two marks of
`X`, now inner vertices, are exempted when their degrees are not divisible by `ℓ`. -/
theorem et_box_free (σ : Fin 2) (a₁ a₂ b₁ b₂ : ℕ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) {dX : Fin 2 → ℕ} {X : (Fin 2 → L ⊕ R) → K}
    (hX : X ∈ ET B κ ℓ Old ![σ, σ] dX fun _ _ => True) :
    box B σ a₁ a₂ b₁ b₂ X ∈ ET B κ ℓ
      (Old ⊕ {j : Fin 2 // ¬ ℓ ∣ (![a₁ + (a₂ + dX 0), b₁ + (dX 1 + b₂)] : Fin 2 → ℕ) j})
      ![1 - σ, 1 - σ] ![b₁ + a₁, a₂ + b₂] (fun _ _ => True) := by
  have c0 := et_cherry (B := B) (κ := κ) (ℓ := ℓ) σ b₁ a₁ hb₁ ha₁
  have e1' : (![1 - σ, σ, σ] ∘ finRotate 3 : Fin 3 → Fin 2) = ![σ, σ, 1 - σ] := by
    funext i; fin_cases i <;> rfl
  have f1 := et_rotate (a := 1) (w := ![1 - σ, σ, σ]) (by rw [e1']; exact c0)
  have f2 := et_cherryX σ a₂ b₂ ha₂ hb₂ hX
  have hs := et_joinSeam_free (a := 1) (b := 2) (c := 1) (u := ![1 - σ, σ, σ])
    (v := ![1 - σ, σ, σ]) (fun j => by fin_cases j <;> rfl) two_pos (by norm_num)
    (fun j => ¬ ℓ ∣ (![a₁ + (a₂ + dX 0), b₁ + (dX 1 + b₂)] : Fin 2 → ℕ) j)
    (fun j hj => by fin_cases j <;> exact not_not.mp hj) f1 f2
  have w : boundarySeamWord (a := 1) (b := 2) (c := 1) (![1 - σ, σ, σ] : Fin 3 → Fin 2)
      ![1 - σ, σ, σ] = ![1 - σ, 1 - σ] := by
    funext i; fin_cases i <;> rfl
  rw [w] at hs
  refine ET.congr (ET.equiv_old ((Equiv.emptySum Empty Old).sumCongr (Equiv.refl _))
    (Set.mem_of_eq_of_mem ?_ hs)) (fun k => by fin_cases k <;> rfl) (fun _ _ _ => trivial)
  funext p
  simp only [box, boundarySeamContraction]
  refine Finset.sum_congr rfl fun z _ => ?_
  rfl

/-- **The annulus of any two-mark piece**: the marks of the annulus have the degree `m + 1`, and
every new inner vertex has a degree divisible by `m + 1`, except the marks of `X` whose degrees
are not. -/
theorem et_ann_free (m : ℕ) (hm : 0 < m) {dX : Fin 2 → ℕ} {X : (Fin 2 → L ⊕ R) → K}
    (hX : X ∈ ET B κ (m + 1) Old ![0, 0] dX fun _ _ => True) :
    ann B m X ∈ ET B κ (m + 1) (Old ⊕ {i : Fin 2 // ¬ m + 1 ∣ dX i}) (fun _ => 0) ![m + 1, m + 1]
      (fun _ _ => True) := by
  have h1 := et_box_free (B := B) 0 m 1 1 m hm one_pos one_pos hm hX
  have w1 : (![1 - 0, 1 - 0] : Fin 2 → Fin 2) = ![1, 1] := by funext i; fin_cases i <;> rfl
  rw [w1] at h1
  have h2 := et_box (B := B) 1 1 m m 1 one_pos hm hm one_pos h1
    (Dvd.intro 2 (by simp; ring)) (Dvd.intro 2 (by simp; ring))
  have w2 : (![1 - 1, 1 - 1] : Fin 2 → Fin 2) = fun _ => 0 := by
    funext i; fin_cases i <;> rfl
  rw [w2] at h2
  have sub : {j : Fin 2 // ¬ m + 1 ∣ (![m + (1 + dX 0), 1 + (dX 1 + m)] : Fin 2 → ℕ) j} ≃
      {i : Fin 2 // ¬ m + 1 ∣ dX i} := Equiv.subtypeEquivRight fun j => by
    fin_cases j
    · show ¬ m + 1 ∣ m + (1 + dX 0) ↔ ¬ m + 1 ∣ dX 0
      rw [show m + (1 + dX 0) = (m + 1) + dX 0 by ring, Nat.dvd_add_right (dvd_refl _)]
    · show ¬ m + 1 ∣ 1 + (dX 1 + m) ↔ ¬ m + 1 ∣ dX 1
      rw [show 1 + (dX 1 + m) = (m + 1) + dX 1 by ring, Nat.dvd_add_right (dvd_refl _)]
  exact ET.congr (ET.equiv_old ((Equiv.refl Old).sumCongr sub) h2) (fun k => by fin_cases k <;> simp)
    (fun _ _ _ => trivial)

/-- **The averaging annulus of any gadget.** Let `G` be a plane graph, connected or not, with two
distinct row terminals on its outer face, and `m ≥ 1`. Its averaging annulus, with bundles of `1`
and `m` edges, is a plane graph `G'` with two distinct row terminals on its outer face, both of
degree `m + 1`; the inner vertices of `G` are inner vertices of `G'` (`emb` on `V`); the
terminals `i` of `G` of degree not divisible by `m + 1` are inner vertices of `G'` (`emb` on the
second summand); every other inner vertex of `G'` has a degree divisible by `m + 1`; `G'` is
connected if `G` is; and the value of `G'` is the annulus of the value of `G`. -/
theorem exists_annulus_graph_free (m : ℕ) (hm : 0 < m) {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin 2 ⊕ V) E) (hD : Nonempty (OrderedBoundaryDrawing G)) (sort : V → Fin 2) :
    ∃ (V' E' : Type) (_ : Fintype V') (_ : Fintype E') (G' : MultiGraph (Fin 2 ⊕ V') E')
      (sort' : V' → Fin 2) (emb : V ⊕ {i : Fin 2 // ¬ m + 1 ∣ G.degree (.inl i)} → V'),
      Nonempty (OrderedBoundaryDrawing G') ∧ (GraphConnected G → GraphConnected G') ∧
        (∀ i, G'.degree (.inl i) = m + 1) ∧ Function.Injective emb ∧
        (∀ v', m + 1 ∣ G'.degree (.inr v') ∨ ∃ o, emb o = v') ∧
        typedBoundaryGraphValue G' (fun _ => doubleTable B) shoreOf
            (Sum.elim (fun _ => 0) sort') =
          ann B m (typedBoundaryGraphValue G (fun _ => doubleTable B) shoreOf
            (Sum.elim ![0, 0] sort)) := by
  have hX : typedBoundaryGraphValue G (fun _ => doubleTable B) shoreOf (Sum.elim ![0, 0] sort) ∈
      ET B (GraphConnected G) (m + 1) V ![0, 0] (fun i => G.degree (.inl i)) (fun _ _ => True) :=
    ⟨V, E, inferInstance, inferInstance, G, hD, fun _ => rfl,
      fun conn => linked_of_graphConnected two_pos conn,
      ⟨id, Function.injective_id, fun v => Or.inr ⟨v, rfl⟩⟩, sort, rfl⟩
  obtain ⟨V', E', _, _, G', D', deg, hL, ⟨emb, inj, hN⟩, sort', hval⟩ :=
    et_ann_free (B := B) m hm hX
  exact ⟨V', E', inferInstance, inferInstance, G', sort', emb, D', fun hc => (hL hc).graphConnected,
    fun i => by fin_cases i <;> simp [deg], inj, hN, hval.symm⟩

end Generic

section Lift

open SymPlGH.Assembly SymPlGH.Hardness.Sorted

variable {l r : ℕ} {K : Type} [Field K] (ι : K →+* ℂ) {B : Fin l → Fin r → K}
  (P : PeriodicLift fun x y => ι (B x y))

/-- The value of a gadget with two row terminals. -/
abbrev gadgetValue {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin 2 ⊕ V) E)
    (w : Fin 2 → Fin 2) (sort : V → Fin 2) : (Fin 2 → Fin l ⊕ Fin r) → K :=
  typedBoundaryGraphValue G (fun _ => doubleTable (Matrix.of B)) shoreOf (Sum.elim w sort)

/-- The annulus claims of Lemma 28.2(iv) for one gadget, at the period `m + 1`, with value read
on twin classes through `Z`. -/
def AnnulusOf (m : ℕ) {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin 2 ⊕ V) E)
    (Z : Matrix (Fin P.order) (Fin P.order) ℂ) : Prop :=
  ∃ (V' E' : Type) (_ : Fintype V') (_ : Fintype E') (G' : MultiGraph (Fin 2 ⊕ V') E')
      (sort' : V' → Fin 2) (emb : V ⊕ {i : Fin 2 // ¬ m + 1 ∣ G.degree (.inl i)} → V'),
    Nonempty (OrderedBoundaryDrawing G') ∧ (GraphConnected G → GraphConnected G') ∧
      (∀ i, G'.degree (.inl i) = m + 1) ∧ Function.Injective emb ∧
      (∀ v', m + 1 ∣ G'.degree (.inr v') ∨ ∃ o, emb o = v') ∧
      ∀ x₁ x₂, ι (gadgetValue (B := B) G' (fun _ => 0) sort' ![Sum.inl x₁, Sum.inl x₂]) =
        annConst ι P m * Z (P.rowClass x₁) (P.rowClass x₂)

theorem annulusOf_of (m : ℕ) (hm : P.period = m + 1) {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin 2 ⊕ V) E) (hD : Nonempty (OrderedBoundaryDrawing G)) (sort : V → Fin 2)
    (Y : Matrix (Fin P.order) (Fin P.order) ℂ)
    (hY : ∀ s s', ι (gadgetValue (B := B) G ![0, 0] sort ![Sum.inl s, Sum.inl s']) =
      Y (P.rowClass s) (P.rowClass s')) :
    AnnulusOf ι P m G (Channel.phi P.core Y) := by
  have hm1 : 0 < m := by have := P.two_le_period; omega
  obtain ⟨V', E', _, _, G', sort', emb, D', conn, deg, inj, hN, hval⟩ :=
    exists_annulus_graph_free (B := Matrix.of B) m hm1 G hD sort
  refine ⟨V', E', inferInstance, inferInstance, G', sort', emb, D', conn, deg, inj, hN,
    fun x₁ x₂ => ?_⟩
  simp only [gadgetValue]
  rw [hval]
  exact ann_read ι P m hm Y hY x₁ x₂

/-- **Lemma 28.2(iv)** (the averaging annulus). Let `G` be a gadget with two terminals on the
left (a plane graph with two distinct row terminals on its outer face), whose value `F` is
constant on pairs of twin classes, read on the classes as `Y`; let the period be `ℓ = m + 1`.
Then the averaging annulus of `G`, with the first terminal of `G` at `w` and the second at `z`,
has two terminals of degree `ℓ` on the left; its new inner vertices `c, c'` are neutral, and `w`
and `z` are neutral if the terminals of `G` are (the only inner vertices of the annulus that
need not be neutral are those of `G` and its terminals of degree not divisible by `ℓ`); it is
connected if `G` is; and its value, on twin classes, is `annConst` times `Φ(F)`, where `annConst`
is not zero. With the two terminals of `G` exchanged (the reflected gadget), the same holds and the
value is the same multiple of `Φ(Fᵀ) = Φ(F)ᵀ`. -/
theorem lemma_28_2_iv (m : ℕ) (hm : P.period = m + 1) {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin 2 ⊕ V) E) (hD : Nonempty (OrderedBoundaryDrawing G)) (sort : V → Fin 2)
    (Y : Matrix (Fin P.order) (Fin P.order) ℂ)
    (hY : ∀ s s', ι (gadgetValue (B := B) G ![0, 0] sort ![Sum.inl s, Sum.inl s']) =
      Y (P.rowClass s) (P.rowClass s')) :
    annConst ι P m ≠ 0 ∧ AnnulusOf ι P m G (Channel.phi P.core Y) ∧
      (∀ s s', ι (gadgetValue (B := B) (reflectedBoundaryGraph G) ![0, 0] sort
        ![Sum.inl s, Sum.inl s']) = Yᵀ (P.rowClass s) (P.rowClass s')) ∧
      AnnulusOf ι P m (reflectedBoundaryGraph G) (Channel.phi P.core Yᵀ) ∧
      Channel.phi P.core Yᵀ = (Channel.phi P.core Y)ᵀ := by
  have hR : Nonempty (OrderedBoundaryDrawing (reflectedBoundaryGraph G)) :=
    let ⟨D⟩ := hD; ⟨D.reflectBoundary⟩
  have hYr : ∀ s s', ι (gadgetValue (B := B) (reflectedBoundaryGraph G) ![0, 0] sort
      ![Sum.inl s, Sum.inl s']) = Yᵀ (P.rowClass s) (P.rowClass s') := by
    intro s s'
    simp only [gadgetValue]
    rw [typedBoundaryGraphValue_portMap G (reflectedBoundaryGraph G) (Fin.revPerm (n := 2))
      Fin.rev_surjective (fun _ => rfl) (fun _ => rfl)]
    have w0 : (fun i : Fin 2 => (![0, 0] : Fin 2 → Fin 2) (Fin.revPerm i)) = ![0, 0] := by
      funext i; fin_cases i <;> rfl
    have w1 : ((![Sum.inl s, Sum.inl s'] : Fin 2 → Fin l ⊕ Fin r) ∘ Fin.revPerm) =
        ![Sum.inl s', Sum.inl s] := by
      funext i; fin_cases i <;> rfl
    rw [w0, w1]
    exact hY s' s
  have : NeZero P.order := ⟨P.order_pos.ne'⟩
  exact ⟨annConst_ne_zero ι P m, annulusOf_of ι P m hm G hD sort Y hY, hYr,
    annulusOf_of ι P m hm _ hR sort Yᵀ hYr, Averaging.phi_transpose P.core Y⟩

end Lift

end SymPlGH.Paper.AnnulusFree
