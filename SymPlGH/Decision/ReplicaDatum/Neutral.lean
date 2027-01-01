module

public import SymPlGH.Decision.ReplicaDatum.Cyclic
public import SymPlGH.Decision.Even.Sound

/-!
# The neutral pair at the replica

Section 42, the replica of a cyclic datum: at finite type each such native span in the replica satisfies
the linear test of Theorem 41.3, because every original diagram that contributes has, up to scale, a table in
the entry field, and has torsion ratios given by parallel powers at the two bare terminals. Conversely, it is
enough for the tested space to contain the replicas of the connected bare tables that have these two terminals
and both degrees divisible by `h`.

* `cycRelabel`: a cyclic gadget of another palette with the same graph, ports and tags, every mark
  relabelled; it keeps connectivity, unmarked ports and terminal tags.
* `tensor_cycRelabel_replica`, `tensor_cycRelabel_origin`: if the palettes are related by
  replication, the relabelled gadget of the replica has the replica tensor, and the relabelled
  original of a gadget of the replica has the given tensor as its replica.
* `replicaThrough_mem_leftNeutralTables`: the replica of every neutral table of `C` is a neutral
  table of the replica.
* `exists_leftNeutralTables_of_replicaThrough`: every neutral table of the replica is the replica
  of a neutral table of `C`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.ReplicaDatum

open SymPlGH.TwoSorted SymPlGH.Decision.Replica
open scoped BigOperators

section Relabel

variable {n period l₁ r₁ l₂ r₂ : ℕ} {word : Fin n → Bool} {P₁ : Presentation l₁ r₁}
  {R₁ : ResiduePalette P₁} {P₂ : Presentation l₂ r₂} {R₂ : ResiduePalette P₂}

/-- **The same cyclic gadget in another palette**: the same graph, ordered ports and tags, every
mark relabelled by `τ`; legal when `τ` keeps the grades and the orders agree. -/
def cycRelabel (τL : Fin P₁.leftFields.length → Fin P₂.leftFields.length)
    (τR : Fin P₁.rightFields.length → Fin P₂.rightFields.length)
    (horderL : R₂.leftOrder = R₁.leftOrder) (horderR : R₂.rightOrder = R₁.rightOrder)
    (hgradeL : ∀ ν, R₂.left_grade (τL ν) = R₁.left_grade ν)
    (hgradeR : ∀ ν, R₂.right_grade (τR ν) = R₁.right_grade ν)
    (G : CyclicBoundaryGadget R₁ period word) : CyclicBoundaryGadget R₂ period word where
  graph := G.graph
  ports := G.ports
  typed := G.typed
  ordered := G.ordered
  left v := (G.left v).map fun e => (τL e.1, e.2)
  right w := (G.right w).map fun e => (τR e.1, e.2)
  leftLift v entry h := by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    show e.2.val ≡ R₂.left_grade (τL e.1) [MOD R₂.leftOrder]
    rw [hgradeL, horderL]
    exact G.leftLift v e he
  rightLift w entry h := by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    show e.2.val ≡ R₂.right_grade (τR e.1) [MOD R₂.rightOrder]
    rw [hgradeR, horderR]
    exact G.rightLift w e he
  leftClosed v off := by
    rw [List.map_map]
    exact G.leftClosed v off
  rightClosed w off := by
    rw [List.map_map]
    exact G.rightClosed w off

variable (τL : Fin P₁.leftFields.length → Fin P₂.leftFields.length)
  (τR : Fin P₁.rightFields.length → Fin P₂.rightFields.length)
  (horderL : R₂.leftOrder = R₁.leftOrder) (horderR : R₂.rightOrder = R₁.rightOrder)
  (hgradeL : ∀ ν, R₂.left_grade (τL ν) = R₁.left_grade ν)
  (hgradeR : ∀ ν, R₂.right_grade (τR ν) = R₁.right_grade ν)

/-- Relabelling keeps the terminal tags: they depend only on the graph, the ports and the tags. -/
theorem terminalTag_cycRelabel (G : CyclicBoundaryGadget R₁ period word) (positive : 0 < period) :
    (cycRelabel τL τR horderL horderR hgradeL hgradeR G).terminalTag positive =
      G.terminalTag positive := by
  funext i
  simp only [CyclicBoundaryGadget.terminalTag, cycRelabel, List.map_map, Function.comp_def]
  rfl

/-- Relabelling keeps unmarked ports. -/
theorem cycRelabel_left_eq_nil {G : CyclicBoundaryGadget R₁ period word} {v} (h : G.left v = []) :
    (cycRelabel τL τR horderL horderR hgradeL hgradeR G).left v = [] := by
  change (G.left v).map _ = []
  rw [h, List.map_nil]

/-- The local gadget of the relabelled gadget carries the relabelled marks. -/
theorem cycRelabel_toLocal (G : CyclicBoundaryGadget R₁ period word)
    (ld₁ : R₁.leftOrder ∣ period) (rd₁ : R₁.rightOrder ∣ period)
    (ld₂ : R₂.leftOrder ∣ period) (rd₂ : R₂.rightOrder ∣ period) :
    (cycRelabel τL τR horderL horderR hgradeL hgradeR G).toLocal ld₂ rd₂ =
      carry (G.toLocal ld₁ rd₁) (fun v => ((G.left v).map fun e => (τL e.1, e.2)).map Prod.fst)
        (fun w => ((G.right w).map fun e => (τR e.1, e.2)).map Prod.fst)
        ((cycRelabel τL τR horderL horderR hgradeL hgradeR G).toLocal ld₂ rd₂).legal :=
  rfl

end Relabel

section Pairs

variable {d l r : ℕ}

/-- The coordinate colours of a pair of left replica colours are the pairs of digits. -/
theorem coordColour_comp_pair (i : Fin d) (a b : Fin (l ^ d)) :
    (coordColour (r := r) d i ∘ ![Sum.inl a, Sum.inl b]) =
      ![Sum.inl (digits l d a i), Sum.inl (digits l d b i)] := by
  funext j
  fin_cases j <;> rfl

end Pairs

section Forall

variable {α β γ : Type*}

/-- Replacing first components by a related map gives a pointwise related list. -/
theorem forall₂_map_fst_left (rel : β → α → Prop) (τ : α → β) (h : ∀ a, rel (τ a) a)
    (l : List (α × γ)) : List.Forall₂ rel ((l.map fun e => (τ e.1, e.2)).map Prod.fst) (l.map Prod.fst) := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons e rest ih => exact List.Forall₂.cons (h e.1) ih

/-- Replacing first components by a related map gives a pointwise related list, in the other order. -/
theorem forall₂_map_fst_right (rel : α → β → Prop) (σ : α → β) (h : ∀ a, rel a (σ a))
    (l : List (α × γ)) : List.Forall₂ rel (l.map Prod.fst) ((l.map fun e => (σ e.1, e.2)).map Prod.fst) := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons e rest ih => exact List.Forall₂.cons (h e.1) ih

end Forall

section ReplicaPalettes

variable {d n period l r : ℕ} {word : Fin n → Bool} {P : Presentation l r}
  {R : ResiduePalette P} {Q : Presentation (l ^ d) (r ^ d)} {S : ResiduePalette Q}

/-- **The relabelled gadget of the replica has the replica tensor** (Lemma 41.2: the replica
table on assignments `(x_1,…,x_d)` is `∏_i f(x_i)`). -/
theorem tensor_cycRelabel_replica (φ : P.field.K →+* Q.field.K) (hd : 0 < d)
    (hblock : ∀ x y, Q.block x y = ∏ i, φ (P.block (digits l d x i) (digits r d y i)))
    (τL : Fin P.leftFields.length → Fin Q.leftFields.length)
    (τR : Fin P.rightFields.length → Fin Q.rightFields.length)
    (hτL : ∀ ν x, Q.leftFields.get (τL ν) x = ∏ i, φ (P.leftFields.get ν (digits l d x i)))
    (hτR : ∀ ν y, Q.rightFields.get (τR ν) y = ∏ i, φ (P.rightFields.get ν (digits r d y i)))
    (horderL : S.leftOrder = R.leftOrder) (horderR : S.rightOrder = R.rightOrder)
    (hgradeL : ∀ ν, S.left_grade (τL ν) = R.left_grade ν)
    (hgradeR : ∀ ν, S.right_grade (τR ν) = R.right_grade ν)
    (G : CyclicBoundaryGadget R period word)
    (ld₁ : R.leftOrder ∣ period) (rd₁ : R.rightOrder ∣ period)
    (ld₂ : S.leftOrder ∣ period) (rd₂ : S.rightOrder ∣ period) :
    ((cycRelabel τL τR horderL horderR hgradeL hgradeR G).toLocal ld₂ rd₂).tensor =
      repTensor φ d (G.toLocal ld₁ rd₁).tensor := by
  rw [cycRelabel_toLocal τL τR horderL horderR hgradeL hgradeR G ld₁ rd₁ ld₂ rd₂]
  refine tensor_carry φ hd _ _ _ _ hblock (fun v x => ?_) (fun w y => ?_)
  · exact gradedProductTable_of_forall₂ φ
      (forall₂_map_fst_left (fun μ ν => ∀ x, Q.leftFields.get μ x = ∏ i, φ (P.leftFields.get ν (digits l d x i)))
        τL hτL (G.left v)) x
  · exact gradedProductTable_of_forall₂ φ
      (forall₂_map_fst_left (fun μ ν => ∀ y, Q.rightFields.get μ y = ∏ i, φ (P.rightFields.get ν (digits r d y i)))
        τR hτR (G.right w)) y

/-- **A gadget of the replica is the replica of its relabelled original** (Section 42: a
replica diagram has an original with the same incidences, by an original for every
generator with its label). -/
theorem tensor_cycRelabel_origin (φ : P.field.K →+* Q.field.K) (hd : 0 < d)
    (hblock : ∀ x y, Q.block x y = ∏ i, φ (P.block (digits l d x i) (digits r d y i)))
    (σL : Fin Q.leftFields.length → Fin P.leftFields.length)
    (σR : Fin Q.rightFields.length → Fin P.rightFields.length)
    (hσL : ∀ μ x, Q.leftFields.get μ x = ∏ i, φ (P.leftFields.get (σL μ) (digits l d x i)))
    (hσR : ∀ μ y, Q.rightFields.get μ y = ∏ i, φ (P.rightFields.get (σR μ) (digits r d y i)))
    (horderL : R.leftOrder = S.leftOrder) (horderR : R.rightOrder = S.rightOrder)
    (hgradeL : ∀ μ, R.left_grade (σL μ) = S.left_grade μ)
    (hgradeR : ∀ μ, R.right_grade (σR μ) = S.right_grade μ)
    (H : CyclicBoundaryGadget S period word)
    (ld₁ : R.leftOrder ∣ period) (rd₁ : R.rightOrder ∣ period)
    (ld₂ : S.leftOrder ∣ period) (rd₂ : S.rightOrder ∣ period) :
    (H.toLocal ld₂ rd₂).tensor =
      repTensor φ d ((cycRelabel σL σR horderL horderR hgradeL hgradeR H).toLocal ld₁ rd₁).tensor := by
  have := tensor_carry (S := S) φ hd ((cycRelabel σL σR horderL horderR hgradeL hgradeR H).toLocal ld₁ rd₁)
    (fun v => (H.left v).map Prod.fst) (fun w => (H.right w).map Prod.fst) (H.toLocal ld₂ rd₂).legal
    hblock (fun v x => ?_) (fun w y => ?_)
  · exact this
  · exact gradedProductTable_of_forall₂ φ
      (forall₂_map_fst_right (fun μ ν => ∀ x, Q.leftFields.get μ x = ∏ i, φ (P.leftFields.get ν (digits l d x i)))
        σL hσL (H.left v)) x
  · exact gradedProductTable_of_forall₂ φ
      (forall₂_map_fst_right (fun μ ν => ∀ y, Q.rightFields.get μ y = ∏ i, φ (P.rightFields.get ν (digits r d y i)))
        σR hσR (H.right w)) y

end ReplicaPalettes

end SymPlGH.Decision.ReplicaDatum

namespace SymPlGH.TwoSorted.FramedCyclicPresentation

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Decision.ReplicaDatum
open scoped BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  {period : ℕ} (C : FramedCyclicPresentation D period) (d : ℕ) {F : ExactFieldPresentation}
  (ψ : P.field.K →+* F.K) (L : ExactFieldPresentation) (embed : F.K →ₐ[ℚ] L.K)
  (ext : C.field.K →ₐ[ℚ] L.K) (compat : ∀ z, embed (ψ z) = ext (C.embed z))
  (preserveF : ∀ x, L.intoQbar (embed x) = F.intoQbar x)
  (preserveC : ∀ x, L.intoQbar (ext x) = C.field.intoQbar x)

/-- The presentation of the cyclic palette of `C`: the normalized block and the fields read in the
field of the normalization. -/
abbrev palettePresentation : Presentation q q :=
  (D.presentation.coefficientExtend C.embed.toRingHom).edgeScaled C.root⁻¹

/-- The presentation of the cyclic palette of the replica. -/
abbrev replicaPalettePresentation : Presentation (q ^ d) (q ^ d) :=
  ((D.replica d ψ).presentation.coefficientExtend
    (C.replicaThrough d ψ L embed ext compat preserveF preserveC).embed.toRingHom).edgeScaled
    (C.replicaThrough d ψ L embed ext compat preserveF preserveC).root⁻¹

/-- The left palette label of the replica carrying the replica of a left palette field of `C`. -/
def paletteReplicaLeft (ν : Fin C.palettePresentation.leftFields.length) :
    Fin (C.replicaPalettePresentation d ψ L embed ext compat preserveF preserveC).leftFields.length :=
  coefficientLeftLabel (P := (D.replica d ψ).presentation)
    (C.replicaThrough d ψ L embed ext compat preserveF preserveC).embed.toRingHom
    (D.replicaLeftLabel d ψ ((coefficientLeftLabel (P := D.presentation) C.embed.toRingHom).symm ν))

/-- The right palette label of the replica carrying the replica of a right palette field of `C`. -/
def paletteReplicaRight (ν : Fin C.palettePresentation.rightFields.length) :
    Fin (C.replicaPalettePresentation d ψ L embed ext compat preserveF preserveC).rightFields.length :=
  coefficientRightLabel (P := (D.replica d ψ).presentation)
    (C.replicaThrough d ψ L embed ext compat preserveF preserveC).embed.toRingHom
    (D.replicaRightLabel d ψ ((coefficientRightLabel (P := D.presentation) C.embed.toRingHom).symm ν))

/-- The left palette label of `C` carrying an original of a left palette field of the replica. -/
def paletteOriginLeft
    (μ : Fin (C.replicaPalettePresentation d ψ L embed ext compat preserveF preserveC).leftFields.length) :
    Fin C.palettePresentation.leftFields.length :=
  coefficientLeftLabel (P := D.presentation) C.embed.toRingHom
    (D.replicaLeftOrigin d ψ ((coefficientLeftLabel (P := (D.replica d ψ).presentation)
      (C.replicaThrough d ψ L embed ext compat preserveF preserveC).embed.toRingHom).symm μ))

/-- The right palette label of `C` carrying an original of a right palette field of the replica. -/
def paletteOriginRight
    (μ : Fin (C.replicaPalettePresentation d ψ L embed ext compat preserveF preserveC).rightFields.length) :
    Fin C.palettePresentation.rightFields.length :=
  coefficientRightLabel (P := D.presentation) C.embed.toRingHom
    (D.replicaRightOrigin d ψ ((coefficientRightLabel (P := (D.replica d ψ).presentation)
      (C.replicaThrough d ψ L embed ext compat preserveF preserveC).embed.toRingHom).symm μ))

/-- A left palette field of `C` read through the normalization embedding. -/
theorem palette_leftFields_get (ν : Fin C.palettePresentation.leftFields.length) (z : Fin q) :
    C.palettePresentation.leftFields.get ν z =
      C.embed (D.presentation.leftFields.get
        ((coefficientLeftLabel (P := D.presentation) C.embed.toRingHom).symm ν) z) :=
  coefficientLeftLabel_get (P := D.presentation) C.embed.toRingHom
    ((coefficientLeftLabel (P := D.presentation) C.embed.toRingHom).symm ν) z

/-- A right palette field of `C` read through the normalization embedding. -/
theorem palette_rightFields_get (ν : Fin C.palettePresentation.rightFields.length) (z : Fin q) :
    C.palettePresentation.rightFields.get ν z =
      C.embed (D.presentation.rightFields.get
        ((coefficientRightLabel (P := D.presentation) C.embed.toRingHom).symm ν) z) :=
  coefficientRightLabel_get (P := D.presentation) C.embed.toRingHom
    ((coefficientRightLabel (P := D.presentation) C.embed.toRingHom).symm ν) z

/-- The replicated left palette field is the product of the extended fields at the digits. -/
theorem paletteReplicaLeft_get (ν : Fin C.palettePresentation.leftFields.length) (x : Fin (q ^ d)) :
    (C.replicaPalettePresentation d ψ L embed ext compat preserveF preserveC).leftFields.get
        (C.paletteReplicaLeft d ψ L embed ext compat preserveF preserveC ν) x =
      ∏ i, ext (C.palettePresentation.leftFields.get ν (digits q d x i)) := by
  have h2 := coefficientLeftLabel_get (P := (D.replica d ψ).presentation)
    (C.replicaThrough d ψ L embed ext compat preserveF preserveC).embed.toRingHom
    (D.replicaLeftLabel d ψ ((coefficientLeftLabel (P := D.presentation) C.embed.toRingHom).symm ν)) x
  refine h2.trans ?_
  rw [(D.replicaLeftLabel_spec d ψ _).2, repTable_apply]
  change embed (∏ i, ψ _) = _
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [C.palette_leftFields_get]
  exact compat _

/-- The replicated right palette field is the product of the extended fields at the digits. -/
theorem paletteReplicaRight_get (ν : Fin C.palettePresentation.rightFields.length) (y : Fin (q ^ d)) :
    (C.replicaPalettePresentation d ψ L embed ext compat preserveF preserveC).rightFields.get
        (C.paletteReplicaRight d ψ L embed ext compat preserveF preserveC ν) y =
      ∏ i, ext (C.palettePresentation.rightFields.get ν (digits q d y i)) := by
  have h2 := coefficientRightLabel_get (P := (D.replica d ψ).presentation)
    (C.replicaThrough d ψ L embed ext compat preserveF preserveC).embed.toRingHom
    (D.replicaRightLabel d ψ ((coefficientRightLabel (P := D.presentation) C.embed.toRingHom).symm ν)) y
  refine h2.trans ?_
  rw [(D.replicaRightLabel_spec d ψ _).2, repTable_apply]
  change embed (∏ i, ψ _) = _
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [C.palette_rightFields_get]
  exact compat _

/-- Every left field of the replica palette is the product of the extended origin field at the
    digits. -/
theorem paletteOriginLeft_get
    (μ : Fin (C.replicaPalettePresentation d ψ L embed ext compat preserveF preserveC).leftFields.length)
    (x : Fin (q ^ d)) :
    (C.replicaPalettePresentation d ψ L embed ext compat preserveF preserveC).leftFields.get μ x =
      ∏ i, ext (C.palettePresentation.leftFields.get
        (C.paletteOriginLeft d ψ L embed ext compat preserveF preserveC μ) (digits q d x i)) := by
  have h2 := coefficientLeftLabel_get (P := (D.replica d ψ).presentation)
    (C.replicaThrough d ψ L embed ext compat preserveF preserveC).embed.toRingHom
    ((coefficientLeftLabel (P := (D.replica d ψ).presentation)
      (C.replicaThrough d ψ L embed ext compat preserveF preserveC).embed.toRingHom).symm μ) x
  refine h2.trans ?_
  rw [(D.replicaLeftOrigin_spec d ψ _).2, repTable_apply]
  change embed (∏ i, ψ _) = _
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [C.palette_leftFields_get]
  exact compat _

/-- Every right field of the replica palette is the product of the extended origin field at the
    digits. -/
theorem paletteOriginRight_get
    (μ : Fin (C.replicaPalettePresentation d ψ L embed ext compat preserveF preserveC).rightFields.length)
    (y : Fin (q ^ d)) :
    (C.replicaPalettePresentation d ψ L embed ext compat preserveF preserveC).rightFields.get μ y =
      ∏ i, ext (C.palettePresentation.rightFields.get
        (C.paletteOriginRight d ψ L embed ext compat preserveF preserveC μ) (digits q d y i)) := by
  have h2 := coefficientRightLabel_get (P := (D.replica d ψ).presentation)
    (C.replicaThrough d ψ L embed ext compat preserveF preserveC).embed.toRingHom
    ((coefficientRightLabel (P := (D.replica d ψ).presentation)
      (C.replicaThrough d ψ L embed ext compat preserveF preserveC).embed.toRingHom).symm μ) y
  refine h2.trans ?_
  rw [(D.replicaRightOrigin_spec d ψ _).2, repTable_apply]
  change embed (∏ i, ψ _) = _
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [C.palette_rightFields_get]
  exact compat _

/-- The replicated left palette field has the grade of its origin. -/
theorem paletteReplicaLeft_grade (ν : Fin C.palettePresentation.leftFields.length) :
    (C.replicaThrough d ψ L embed ext compat preserveF preserveC).palette.left_grade
        (C.paletteReplicaLeft d ψ L embed ext compat preserveF preserveC ν) = C.palette.left_grade ν := by
  change (D.replica d ψ).residuePalette.left_grade ((coefficientLeftLabel embed.toRingHom).symm
      (coefficientLeftLabel embed.toRingHom (D.replicaLeftLabel d ψ _))) % _ =
    D.residuePalette.left_grade _ % _
  rw [Equiv.symm_apply_apply, (D.replicaLeftLabel_spec d ψ _).1]
  rfl

/-- The replicated right palette field has the grade of its origin. -/
theorem paletteReplicaRight_grade (ν : Fin C.palettePresentation.rightFields.length) :
    (C.replicaThrough d ψ L embed ext compat preserveF preserveC).palette.right_grade
        (C.paletteReplicaRight d ψ L embed ext compat preserveF preserveC ν) =
      C.palette.right_grade ν := by
  change (D.replica d ψ).residuePalette.right_grade ((coefficientRightLabel embed.toRingHom).symm
      (coefficientRightLabel embed.toRingHom (D.replicaRightLabel d ψ _))) % _ =
    D.residuePalette.right_grade _ % _
  rw [Equiv.symm_apply_apply, (D.replicaRightLabel_spec d ψ _).1]
  rfl

/-- The origin of a left field of the replica palette has its grade. -/
theorem paletteOriginLeft_grade
    (μ : Fin (C.replicaPalettePresentation d ψ L embed ext compat preserveF preserveC).leftFields.length) :
    C.palette.left_grade (C.paletteOriginLeft d ψ L embed ext compat preserveF preserveC μ) =
      (C.replicaThrough d ψ L embed ext compat preserveF preserveC).palette.left_grade μ := by
  change D.residuePalette.left_grade ((coefficientLeftLabel C.embed.toRingHom).symm
      (coefficientLeftLabel C.embed.toRingHom (D.replicaLeftOrigin d ψ _))) % _ =
    (D.replica d ψ).residuePalette.left_grade _ % _
  rw [Equiv.symm_apply_apply, (D.replicaLeftOrigin_spec d ψ _).1]
  rfl

/-- The origin of a right field of the replica palette has its grade. -/
theorem paletteOriginRight_grade
    (μ : Fin (C.replicaPalettePresentation d ψ L embed ext compat preserveF preserveC).rightFields.length) :
    C.palette.right_grade (C.paletteOriginRight d ψ L embed ext compat preserveF preserveC μ) =
      (C.replicaThrough d ψ L embed ext compat preserveF preserveC).palette.right_grade μ := by
  change D.residuePalette.right_grade ((coefficientRightLabel C.embed.toRingHom).symm
      (coefficientRightLabel C.embed.toRingHom (D.replicaRightOrigin d ψ _))) % _ =
    (D.replica d ψ).residuePalette.right_grade _ % _
  rw [Equiv.symm_apply_apply, (D.replicaRightOrigin_spec d ψ _).1]
  rfl

/-- **The replica of a neutral table is a neutral table of the replica** (Theorem 41.3: it
suffices that the tested space contain the replicas of the connected bare tables with these two
terminals and both degrees divisible by `h`): the relabelled gadget of a connected gadget with two
bare left terminals of tag `0` is such a gadget of the replica, with the same graph, and its table
is the replica of the table. -/
theorem replicaThrough_mem_leftNeutralTables (hd : 0 < d) {f : Fin q × Fin q → C.field.K}
    (hf : f ∈ C.leftNeutralTables) :
    (fun p : Fin (q ^ d) × Fin (q ^ d) => SymPlGH.Decision.Replica.replica (fun z => ext (f z)) d
      (fun i => (digits q d p.1 i, digits q d p.2 i))) ∈
      (C.replicaThrough d ψ L embed ext compat preserveF preserveC).leftNeutralTables := by
  obtain ⟨G, hconn, hbare, htag, rfl⟩ := hf
  have ld : C.palette.leftOrder ∣ C.tagPeriod :=
    (Nat.gcd_dvd_left D.leftFramedOrder period).trans C.leftDivides
  have rd : C.palette.rightOrder ∣ C.tagPeriod :=
    (Nat.gcd_dvd_left D.rightFramedOrder period).trans C.rightDivides
  refine ⟨cycRelabel (C.paletteReplicaLeft d ψ L embed ext compat preserveF preserveC)
    (C.paletteReplicaRight d ψ L embed ext compat preserveF preserveC) rfl rfl
    (C.paletteReplicaLeft_grade d ψ L embed ext compat preserveF preserveC)
    (C.paletteReplicaRight_grade d ψ L embed ext compat preserveF preserveC) G, hconn, ?_, ?_, ?_⟩
  · intro i v hv
    exact cycRelabel_left_eq_nil _ _ _ _ _ _ (hbare i v hv)
  · exact (terminalTag_cycRelabel _ _ _ _ _ _ G _).trans htag
  · funext p
    have key := congrFun (tensor_cycRelabel_replica
      (S := (C.replicaThrough d ψ L embed ext compat preserveF preserveC).palette)
      ext.toRingHom hd
      (fun x y => C.replicaThrough_normalizedBlock d ψ L embed ext compat preserveF preserveC x y)
      (C.paletteReplicaLeft d ψ L embed ext compat preserveF preserveC)
      (C.paletteReplicaRight d ψ L embed ext compat preserveF preserveC)
      (C.paletteReplicaLeft_get d ψ L embed ext compat preserveF preserveC)
      (C.paletteReplicaRight_get d ψ L embed ext compat preserveF preserveC) rfl rfl
      (C.paletteReplicaLeft_grade d ψ L embed ext compat preserveF preserveC)
      (C.paletteReplicaRight_grade d ψ L embed ext compat preserveF preserveC) G ld rd ld rd)
      ![Sum.inl p.1, Sum.inl p.2]
    refine Eq.trans ?_ key.symm
    simp only [repTensor, coordColour_comp_pair, SymPlGH.Decision.Replica.replica]
    rfl

/-- **Every neutral table of the replica is the replica of a neutral table** (Theorem 41.3: at finite type
every such native span in the replica passes the linear test, since each contributing original diagram has a
table in the entry field up to scale): a connected gadget of the replica with two bare left terminals of tag
`0` has an original gadget of the same kind, with the same graph and every mark replaced by an original of the
same grade, whose table has the given table as its replica. -/
theorem exists_leftNeutralTables_of_replicaThrough (hd : 0 < d)
    {f' : Fin (q ^ d) × Fin (q ^ d) → L.K}
    (hf' : f' ∈ (C.replicaThrough d ψ L embed ext compat preserveF preserveC).leftNeutralTables) :
    ∃ f ∈ C.leftNeutralTables, f' = fun p : Fin (q ^ d) × Fin (q ^ d) =>
      SymPlGH.Decision.Replica.replica (fun z => ext (f z)) d
        (fun i => (digits q d p.1 i, digits q d p.2 i)) := by
  obtain ⟨H, hconn, hbare, htag, rfl⟩ := hf'
  have ld : C.palette.leftOrder ∣ C.tagPeriod :=
    (Nat.gcd_dvd_left D.leftFramedOrder period).trans C.leftDivides
  have rd : C.palette.rightOrder ∣ C.tagPeriod :=
    (Nat.gcd_dvd_left D.rightFramedOrder period).trans C.rightDivides
  let G := cycRelabel (R₂ := C.palette)
    (C.paletteOriginLeft d ψ L embed ext compat preserveF preserveC)
    (C.paletteOriginRight d ψ L embed ext compat preserveF preserveC) rfl rfl
    (C.paletteOriginLeft_grade d ψ L embed ext compat preserveF preserveC)
    (C.paletteOriginRight_grade d ψ L embed ext compat preserveF preserveC) H
  refine ⟨fun p => (G.toLocal ld rd).tensor ![Sum.inl p.1, Sum.inl p.2],
    ⟨G, hconn, ?_, (terminalTag_cycRelabel _ _ _ _ _ _ H _).trans htag, rfl⟩, ?_⟩
  · intro i v hv
    exact cycRelabel_left_eq_nil _ _ _ _ _ _ (hbare i v hv)
  · funext p
    have key := congrFun (tensor_cycRelabel_origin
      (R := C.palette) (S := (C.replicaThrough d ψ L embed ext compat preserveF preserveC).palette)
      ext.toRingHom hd
      (fun x y => C.replicaThrough_normalizedBlock d ψ L embed ext compat preserveF preserveC x y)
      (C.paletteOriginLeft d ψ L embed ext compat preserveF preserveC)
      (C.paletteOriginRight d ψ L embed ext compat preserveF preserveC)
      (C.paletteOriginLeft_get d ψ L embed ext compat preserveF preserveC)
      (C.paletteOriginRight_get d ψ L embed ext compat preserveF preserveC) rfl rfl
      (C.paletteOriginLeft_grade d ψ L embed ext compat preserveF preserveC)
      (C.paletteOriginRight_grade d ψ L embed ext compat preserveF preserveC) H ld rd ld rd)
      ![Sum.inl p.1, Sum.inl p.2]
    refine key.trans ?_
    simp only [repTensor, coordColour_comp_pair, SymPlGH.Decision.Replica.replica]
    rfl

end SymPlGH.TwoSorted.FramedCyclicPresentation
