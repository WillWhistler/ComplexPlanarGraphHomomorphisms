module

public import SymPlGH.Paper.Section14CompositeRotationDiscSeam
public import SymPlGH.Paper.Section14CompositeInsertBlocks
public import SymPlGH.Paper.Section14CompositeDetachedDisc
public import SymPlGH.Paper.Section14PlusCrossChiShape

/-!
# Every wrap of the family of `D⁺` is a band or a crossing wrap (Lemma 14.43, Step 5; Lemma 14.36)

A wrap (C2) of the family of discs of `D⁺` is formed in four places: the rotation of a content (the wraps by the
duals of the factors of `Y`, with no port and no crossings), the disc of the map of a rotated form (the wraps by the
ports of `Y^∨` crossed by the colour wires of the sides, `rotWrap`), a detached tree (a string crossing the branch,
`crossWrap`), and a cup placed in a front (the wrap of the disc of the bend by the string of the cup, with no port and
no crossings). So every wrap is a band (the empty port and the identity of its string as the crossings) or has the
shape of a crossing wrap (`PlusCrossChiShape`).

* `Disc.WrapsAll`, `Body.WrapsAll`: **every wrap inside satisfies a condition `G` on its port, string and crossings**;
* `Disc.WrapsAll.family`: every disc of the family satisfies it, and `Disc.WrapsAll.wrap`: a wrap satisfies `G`;
* `Disc.WrapsAll.insertCups`: cups placed in a front keep it when every band satisfies `G`;
* `PlusWrapKind`: a band or the shape of a crossing wrap;
* `partsFromWith_wrapKind`, `Record.discAt'_wrapKind`: **every wrap of the disc of every node, with the seams, is a band
  or a crossing wrap**; `Record.discAt'_family_wrapKind`: at every disc of its family.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

section Generic

variable {W A : Type} (G : List W → List W → Term W A → Prop)

mutual
/-- **Every wrap inside satisfies `G`**: the wrap `.wrap p Y χ d` has `G p Y χ`. -/
def Disc.WrapsAll : Disc W A → Prop
  | .local _ _ b => Body.WrapsAll b
  | .wrap p Y chi d => G p Y chi ∧ Disc.WrapsAll d
  | .bend _ => True
  | .pairing d _ _ _ _ => Disc.WrapsAll d
  | .bendFront _ d _ => Disc.WrapsAll d

/-- Every wrap inside the discs of a construction (C1) satisfies `G`. -/
def Body.WrapsAll : Body W A → Prop
  | .nil => True
  | .disc d r => Disc.WrapsAll d ∧ Body.WrapsAll r
  | .leg _ r => Body.WrapsAll r
end

variable {G}

/-- A wrap all of whose wraps satisfy `G` satisfies `G`. -/
theorem Disc.WrapsAll.wrap {p Y : List W} {chi : Term W A} {d : Disc W A} (h : (Disc.wrap p Y chi d).WrapsAll G) :
    G p Y chi :=
  h.1

mutual
/-- **Every disc of the family of a disc all of whose wraps satisfy `G` has the same property.** -/
theorem Disc.WrapsAll.family : ∀ (Δ : Disc W A), Δ.WrapsAll G → ∀ e ∈ Δ.family, e.1.WrapsAll G
  | .local p none b, h, e, he => by
      simp only [Disc.family, List.mem_cons] at he
      rcases he with rfl | he
      · exact h
      · exact Body.WrapsAll.family b h e he
  | .local p (some l) b, h, e, he => by
      simp only [Disc.family, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e', he', rfl⟩
      · exact h
      · exact Body.WrapsAll.family b h e' he'
  | .wrap p X chi d, h, e, he => by
      simp only [Disc.family, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e', he', rfl⟩
      · exact h
      · exact Disc.WrapsAll.family d h.2 e' he'
  | .bend x, _, e, he => by
      simp only [Disc.family, List.mem_singleton] at he
      subst he
      trivial
  | .pairing d L Y R pp, h, e, he => by
      simp only [Disc.family, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e', he', rfl⟩
      · exact h
      · exact Disc.WrapsAll.family d h e' he'
  | .bendFront q d x, h, e, he => by
      simp only [Disc.family, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e', he', rfl⟩
      · exact h
      · exact Disc.WrapsAll.family d h e' he'

/-- Every disc of the families of a construction (C1) all of whose wraps satisfy `G` has the same property. -/
theorem Body.WrapsAll.family : ∀ (b : Body W A), b.WrapsAll G → ∀ e ∈ b.family, e.1.WrapsAll G
  | .nil, _, e, he => by simp [Body.family] at he
  | .disc d r, h, e, he => by
      simp only [Body.family, List.mem_append, List.mem_map] at he
      rcases he with ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
      · exact Disc.WrapsAll.family d h.1 e' he'
      · exact Body.WrapsAll.family r h.2 e' he'
  | .leg w r, h, e, he => by
      simp only [Body.family, List.mem_map] at he
      obtain ⟨e', he', rfl⟩ := he
      exact Body.WrapsAll.family r h e' he'
end

/-- **A wrap of the family of a disc all of whose wraps satisfy `G` satisfies `G`.** -/
theorem Disc.WrapsAll.family_wrap {Δ : Disc W A} (h : Δ.WrapsAll G) {e : Disc W A × List Step} (he : e ∈ Δ.family)
    {p Y : List W} {chi : Term W A} {d : Disc W A} (hw : e.1 = .wrap p Y chi d) : G p Y chi := by
  have := Disc.WrapsAll.family Δ h e he
  rw [hw] at this
  exact this.1

/-- The discs and legs of two constructions (C1) all of whose wraps satisfy `G`. -/
theorem Body.WrapsAll.append : ∀ {b b' : Body W A}, b.WrapsAll G → b'.WrapsAll G → (b.append b').WrapsAll G
  | .nil, _, _, h' => h'
  | .disc _ r, b', h, h' => ⟨h.1, Body.WrapsAll.append (b := r) (b' := b') h.2 h'⟩
  | .leg _ r, b', h, h' => Body.WrapsAll.append (b := r) (b' := b') h h'

variable (K : Kinds W A) (hband : ∀ Y : List W, G [] Y (.ident Y))
include hband

mutual
/-- **A cup placed in the front keeps every wrap satisfying `G`** when every band does: the only new wrap is the band
of the string of a bend round the disc of the new cup. -/
theorem Disc.WrapsAll.insertCup : ∀ (Δ : Disc W A) (n : ℕ) (X : List W), Δ.WrapsAll G →
    (Δ.insertCup K n X).WrapsAll G
  | .local p lam b, n, X, h => by
      unfold Disc.insertCup
      split_ifs
      · exact ⟨trivial, h, trivial⟩
      · exact ⟨h, trivial, trivial⟩
      · exact Body.WrapsAll.insertCup b n X h
  | .wrap p Y chi d, n, X, h => by
      unfold Disc.insertCup
      split_ifs
      · exact ⟨trivial, h, trivial⟩
      · exact ⟨h, trivial, trivial⟩
      · exact ⟨h.1, Disc.WrapsAll.insertCup d _ X h.2⟩
  | .bend Y, n, X, h => by
      unfold Disc.insertCup
      split_ifs
      · exact ⟨trivial, trivial, trivial⟩
      · exact ⟨trivial, trivial, trivial⟩
      · exact ⟨hband Y, trivial⟩
  | .pairing d L Y R pp, n, X, h => by
      unfold Disc.insertCup
      split_ifs
      · exact ⟨trivial, h, trivial⟩
      · exact ⟨h, trivial, trivial⟩
      · exact Disc.WrapsAll.insertCup d _ X h
      · exact Disc.WrapsAll.insertCup d _ X h
  | .bendFront q d Y, n, X, h => by
      unfold Disc.insertCup
      split_ifs
      · exact ⟨trivial, h, trivial⟩
      · exact ⟨h, trivial, trivial⟩
      · exact Disc.WrapsAll.insertCup d _ X h

/-- A cup placed in the front of a construction (C1) keeps every wrap of its discs satisfying `G`. -/
theorem Body.WrapsAll.insertCup : ∀ (b : Body W A) (n : ℕ) (X : List W), b.WrapsAll G →
    (b.insertCup K n X).WrapsAll G
  | .nil, _, _, _ => ⟨trivial, trivial⟩
  | .disc d r, n, X, h => by
      unfold Body.insertCup
      split_ifs
      · exact ⟨Disc.WrapsAll.insertCup d n X h.1, h.2⟩
      · exact ⟨h.1, Body.WrapsAll.insertCup r _ X h.2⟩
  | .leg w r, n, X, h => by
      unfold Body.insertCup
      split_ifs
      · exact ⟨trivial, h⟩
      · exact Body.WrapsAll.insertCup r _ X h
end

/-- **The cups of the blocks of a string keep every wrap satisfying `G`** when every band does. -/
theorem Disc.WrapsAll.insertCups : ∀ (Δ : Disc W A) (n : ℕ) (Xs : List (List W)), Δ.WrapsAll G →
    (Δ.insertCups K n Xs).WrapsAll G
  | _, _, [], h => h
  | Δ, n, X :: Xs, h => Disc.WrapsAll.insertCups _ _ Xs (Disc.WrapsAll.insertCup K hband Δ n X h)

end Generic

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-! ## A band or a crossing wrap -/

/-- **A band or a crossing wrap**: the empty port with the identity of the string `Y` as the crossings, or the port, the
crossings and the string of a crossing wrap (`PlusCrossChiShape`). -/
def PlusWrapKind (p Y : Word) (chi : Term Letter (Piece P)) : Prop :=
  (p = [] ∧ chi = .ident Y) ∨ PlusCrossChiShape Cat ws p chi Y

theorem plusWrapKind_band (Y : Word) : PlusWrapKind Cat ws [] Y (.ident Y) := Or.inl ⟨rfl, rfl⟩

/-! ## The constructions of the nodes -/

local notation "𝐆" => PlusWrapKind Cat ws

/-- The parts of a node have only bands and crossing wraps: in its disc and in its body. -/
def NodeParts.WrapKind (np : NodeParts P) : Prop :=
  (∀ d, np.disc = some d → d.WrapsAll (𝐆)) ∧ ∀ b, np.body = some b → b.WrapsAll (𝐆)

theorem wrapKind_none : NodeParts.WrapKind Cat ws (⟨none, none, none⟩ : NodeParts P) :=
  ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩

variable {Cat ws} in
theorem discParts_wrapKind {d : Disc Letter (Piece P)} (h : d.WrapsAll (𝐆)) :
    (discParts d).WrapKind Cat ws :=
  ⟨fun _ e => (by cases e; exact h), fun _ e => (by cases e; exact ⟨h, trivial⟩)⟩

theorem localParts_wrapKind (x : CExpr P.R.signature) (U V : Word) : (localParts x U V).WrapKind Cat ws :=
  ⟨fun _ e => (by cases e; exact trivial), fun _ e => (by cases e; exact ⟨trivial, trivial⟩)⟩

/-- **The wraps of a content by the duals of the factors are bands.** -/
theorem wrapItems_wrapKind : ∀ (Δ : Disc Letter (Piece P)) (l : List Item), Δ.WrapsAll (𝐆) →
    (wrapItems Cat ws Δ l).WrapsAll (𝐆)
  | _, [], h => h
  | _, _ :: rest, h => wrapItems_wrapKind _ rest ⟨plusWrapKind_band Cat ws _, h⟩

theorem compParts_wrapKind {na nm : NodeParts P} (hm : nm.WrapKind Cat ws) :
    (compParts Cat ws na nm).WrapKind Cat ws := by
  unfold compParts
  split
  · rename_i l b _ hb
    split_ifs
    · exact discParts_wrapKind (hm.2 b hb)
    · exact wrapKind_none Cat ws
  · exact wrapKind_none Cat ws

theorem regroupParts_wrapKind {na nb : NodeParts P} (ha : na.WrapKind Cat ws) (hb : nb.WrapKind Cat ws)
    (T : Option (List Item)) : (regroupParts Cat ws na nb T).WrapKind Cat ws := by
  unfold regroupParts
  rcases hd : na.disc with _ | Δ <;> rcases hp : nb.port with _ | t <;> rcases T with _ | T <;>
    simp only [] <;> first
      | exact compParts_wrapKind Cat ws hb
      | (split_ifs
         · exact discParts_wrapKind (ha.1 Δ hd)
         · exact compParts_wrapKind Cat ws hb)

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

section Rot

variable {Cat ws}

theorem inclR_wrapKind (oR oL : Option (RotSide P)) {Δ : Disc Letter (Piece P)} (h : Δ.WrapsAll (𝐆)) :
    (inclR oR oL Δ).WrapsAll (𝐆) := by
  cases oR <;> simp only [inclR] <;> first | exact h | exact ⟨h, trivial⟩

theorem inclL_wrapKind (oR oL : Option (RotSide P)) {Δ : Disc Letter (Piece P)} (h : Δ.WrapsAll (𝐆)) :
    (inclL Cat oR oL Δ).WrapsAll (𝐆) := by
  cases oL <;> simp only [inclL] <;> first | exact h | exact ⟨h, trivial⟩

theorem adjL_wrapKind (oR oL : Option (RotSide P)) {Δ : Disc Letter (Piece P)} (h : Δ.WrapsAll (𝐆)) :
    (adjL Cat oR oL Δ).WrapsAll (𝐆) := by
  cases oL <;> simp only [adjL] <;> first | exact h | exact ⟨h, trivial⟩

theorem adjR_wrapKind (oR oL : Option (RotSide P)) {Δ : Disc Letter (Piece P)} (h : Δ.WrapsAll (𝐆)) :
    (adjR Cat oR oL Δ).WrapsAll (𝐆) := by
  cases oR <;> simp only [adjR] <;> first | exact h | exact ⟨h, trivial⟩

theorem seamDisc_wrapKind (oR oL : Option (RotSide P)) (ss : Option (RotSide P) × Option (RotSide P))
    {Δ : Disc Letter (Piece P)} (h : Δ.WrapsAll (𝐆)) : (seamDisc Cat oR oL ss Δ).WrapsAll (𝐆) := by
  obtain ⟨sR, sL⟩ := ss
  unfold seamDisc
  refine adjL_wrapKind _ _ (inclL_wrapKind _ _ ?_)
  cases sR <;> simp only [seamAdjR, seamInclR] <;> first | exact h | exact ⟨⟨h, trivial⟩, trivial⟩

end Rot

/-- **The wraps of a rotation by the ports, with the seams, are crossing wraps.** -/
theorem rotWraps'_wrapKind (oR oL : Option (RotSide P)) :
    ∀ (ss : List (Option (RotSide P) × Option (RotSide P))) (D : List (ℕ × Bool)) (Δ : Disc Letter (Piece P)),
      Δ.WrapsAll (𝐆) → (rotWraps' Cat ws oR oL ss D Δ).WrapsAll (𝐆)
  | _, [], _, h => h
  | _, [q], _, h => ⟨Or.inr (plusCrossChiShape_rotWrap Cat ws oR oL q), h⟩
  | ss, q :: q' :: rest, Δ, h =>
      ⟨Or.inr (plusCrossChiShape_rotWrap Cat ws oR oL q),
        seamDisc_wrapKind oR oL _ (rotWraps'_wrapKind oR oL ss.tail (q' :: rest) Δ h)⟩

/-- **The wraps of a rotation by the ports are crossing wraps.** -/
theorem rotWraps_wrapKind (oR oL : Option (RotSide P)) :
    ∀ (D : List (ℕ × Bool)) (Δ : Disc Letter (Piece P)), Δ.WrapsAll (𝐆) →
      (rotWraps Cat ws oR oL D Δ).WrapsAll (𝐆)
  | [], _, h => h
  | q :: rest, Δ, h => ⟨Or.inr (plusCrossChiShape_rotWrap Cat ws oR oL q), rotWraps_wrapKind oR oL rest Δ h⟩

theorem rotMapDisc'_wrapKind (cands : Bool → List Letter) (K : RecordKit)
    (legs : ℕ → Option (List Item × List Item)) {dJ : Option (Disc Letter (Piece P))}
    (hJ : ∀ d, dJ = some d → d.WrapsAll (𝐆)) (i tR tL j k : ℕ) :
    ∀ Δ, rotMapDisc' Cat ws leg cands K legs dJ i tR tL j k = some Δ → Δ.WrapsAll (𝐆) := by
  intro Δ hΔ
  unfold rotMapDisc' at hΔ
  split at hΔ
  · split at hΔ
    · split_ifs at hΔ
      · split at hΔ
        · obtain ⟨ss, -, rfl⟩ := Option.map_eq_some_iff.mp hΔ
          exact inclR_wrapKind _ _ (inclL_wrapKind _ _ (rotWraps'_wrapKind Cat ws _ _ _ _ _
            (adjL_wrapKind _ _ (adjR_wrapKind _ _ (hJ _ rfl)))))
        · cases hΔ
    · cases hΔ
  · cases hΔ

theorem rotMapDisc_wrapKind (K : RecordKit) (legs : ℕ → Option (List Item × List Item))
    {dJ : Option (Disc Letter (Piece P))} (hJ : ∀ d, dJ = some d → d.WrapsAll (𝐆)) (i tR tL j k : ℕ) :
    ∀ Δ, rotMapDisc Cat ws leg K legs dJ i tR tL j k = some Δ → Δ.WrapsAll (𝐆) := by
  intro Δ hΔ
  unfold rotMapDisc at hΔ
  split at hΔ
  · split at hΔ
    · split_ifs at hΔ
      · split at hΔ
        · cases hΔ
          exact inclR_wrapKind _ _ (inclL_wrapKind _ _ (rotWraps_wrapKind Cat ws _ _ _ _
            (adjL_wrapKind _ _ (adjR_wrapKind _ _ (hJ _ rfl)))))
        · cases hΔ
    · cases hΔ
  · cases hΔ

/-! ## The detached trees -/

/-- **The wraps by the blocks of a string crossing the branch are crossing wraps.** -/
theorem crossWraps_wrapKind (s : Bool) :
    ∀ (rs : List (ℕ × Bool)) (D : Disc Letter (Piece P)), D.WrapsAll (𝐆) → (crossWraps Cat ws s rs D).WrapsAll (𝐆)
  | [], _, h => h
  | r :: rest, D, h =>
      ⟨Or.inr (plusCrossChiShape_crossWrap Cat ws s (Cat.flatAddr ws r.1, r.2)), crossWraps_wrapKind s rest D h⟩

theorem detRead_wrapKind (i : ℕ) (s : Bool) (k : ℕ) :
    ∀ (d p j : ℕ) (G : List ℕ) (D : Disc Letter (Piece P)), detRead Cat ws leg i s k d p j G = some D →
      D.WrapsAll (𝐆)
  | 0, p, j, G, D, h => by
      obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.mp h
      trivial
  | d + 1, p, j, G, D, h => by
      simp only [detRead, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨xz, -, D', hD', rfl⟩ := h
      exact crossWraps_wrapKind Cat ws s _ _ (detRead_wrapKind i s k d _ j _ D' hD')

mutual
theorem detTree_wrapKind (i : ℕ) (s : Bool) :
    ∀ (t : RTree) (j : ℕ) (G : List ℕ) (D : Disc Letter (Piece P) × ℕ), detTree Cat ws leg i s t j G = some D →
      D.1.WrapsAll (𝐆)
  | .equality cs, j, G, D, h => detForest_wrapKind i s cs j G D h
  | .crossing _ p inv c, j, G, D, h => by
      simp only [detTree, Option.map_eq_some_iff] at h
      obtain ⟨dc, hdc, rfl⟩ := h
      exact crossWraps_wrapKind Cat ws s _ _ (detTree_wrapKind i s c j _ dc hdc)
  | .readout _ k p d, j, G, D, h => by
      simp only [detTree, Option.map_eq_some_iff] at h
      obtain ⟨D', hD', rfl⟩ := h
      exact detRead_wrapKind Cat ws leg i s k d p j G D' hD'
  | .corner _, _, _, _, h => by simp [detTree] at h

theorem detForest_wrapKind (i : ℕ) (s : Bool) :
    ∀ (cs : RForest) (j : ℕ) (G : List ℕ) (D : Disc Letter (Piece P) × ℕ), detForest Cat ws leg i s cs j G = some D →
      D.1.WrapsAll (𝐆)
  | .nil, _, _, _, h => by simp [detForest] at h
  | .cons t .nil, j, G, D, h => detTree_wrapKind i s t j G D h
  | .cons t (.cons t' rest), j, G, D, h => by
      simp only [detForest, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨dup, -, tj, htj, rj, hrj, rfl⟩ := h
      exact ⟨detForest_wrapKind i s (.cons t' rest) tj.2 G rj hrj, detTree_wrapKind i s t (j + 1) _ tj htj,
        trivial⟩
end

theorem detachedDisc_wrapKind (i : ℕ) (m : Letter) (t : RTree) (G : List ℕ) :
    ∀ D, detachedDisc Cat ws leg i m t G = some D → D.WrapsAll (𝐆) := by
  intro D h
  simp only [detachedDisc, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨incl, -, one, -, dt, hdt, two, -, rfl⟩ := h
  exact ⟨detTree_wrapKind Cat ws leg i _ t 2 G dt hdt, trivial⟩

/-! ## The parts of the nodes -/

/-- **The parts of every node have only bands and crossing wraps** when the parts of the earlier nodes have only
these. -/
theorem nodeParts_wrapKind (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (G : List ℕ)
    (env : ℕ → NodeParts P) (henv : ∀ j, (env j).WrapKind Cat ws) (i : ℕ) (e : ENode) :
    (nodeParts Cat ws leg K legs G env i e).WrapKind Cat ws := by
  cases e with
  | fixed t s g =>
      simp only [nodeParts]
      split
      · exact localParts_wrapKind Cat ws _ _ _
      · exact wrapKind_none Cat ws
  | fixedMap t s g =>
      simp only [nodeParts]
      split
      · exact localParts_wrapKind Cat ws _ _ _
      · exact wrapKind_none Cat ws
  | cup p => exact ⟨fun _ h => (by cases h; trivial), fun _ h => (by cases h; exact ⟨trivial, trivial⟩)⟩
  | ident p => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h; trivial)⟩
  | juxt a b =>
      refine ⟨fun d h => ?_, fun d h => ?_⟩
      · simp only [nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨da, hda, db, hdb, rfl⟩ := h
        exact ⟨(henv a).1 da hda, (henv b).1 db hdb, trivial⟩
      · simp only [nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨ba, hba, bb, hbb, rfl⟩ := h
        exact Body.WrapsAll.append ((henv a).2 ba hba) ((henv b).2 bb hbb)
  | mtensor a b =>
      refine ⟨fun d h => ?_, fun d h => ?_⟩
      · simp only [nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨da, hda, db, hdb, rfl⟩ := h
        exact ⟨(henv a).1 da hda, (henv b).1 db hdb, trivial⟩
      · simp only [nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨ba, hba, bb, hbb, rfl⟩ := h
        exact Body.WrapsAll.append ((henv a).2 ba hba) ((henv b).2 bb hbb)
  | placeCup p a n =>
      simp only [nodeParts]
      split
      · refine ⟨fun d h => ?_, fun d h => ?_⟩
        · obtain ⟨da, hda, rfl⟩ := Option.map_eq_some_iff.mp h
          exact Disc.WrapsAll.insertCups _ (plusWrapKind_band Cat ws) _ _ _ ((henv a).1 da hda)
        · obtain ⟨da, hda, rfl⟩ := Option.map_eq_some_iff.mp h
          exact ⟨Disc.WrapsAll.insertCups _ (plusWrapKind_band Cat ws) _ _ _ ((henv a).1 da hda), trivial⟩
      · exact wrapKind_none Cat ws
  | rotate a k =>
      simp only [nodeParts]
      split
      · exact discParts_wrapKind (wrapItems_wrapKind Cat ws _ _ ((henv a).1 _ ‹_›))
      · exact wrapKind_none Cat ws
  | close a n p =>
      simp only [nodeParts]
      split
      · refine discParts_wrapKind ?_
        unfold Disc.WrapsAll
        exact (henv a).1 _ ‹_›
      · exact wrapKind_none Cat ws
  | apply m a => exact compParts_wrapKind Cat ws (henv m)
  | scalar c a => exact henv a
  | mcomp a b => exact regroupParts_wrapKind Cat ws (henv a) (henv b) _
  | bend a n =>
      simp only [nodeParts]
      split
      · exact discParts_wrapKind ⟨(henv a).1 _ ‹_›, trivial⟩
      · exact wrapKind_none Cat ws
  | detached t w =>
      simp only [nodeParts]
      split
      · split
        · exact discParts_wrapKind (detachedDisc_wrapKind Cat ws leg i _ t G _ ‹_›)
        · exact wrapKind_none Cat ws
      · exact wrapKind_none Cat ws
  | rotMap tR tL j k =>
      simp only [nodeParts]
      split
      · exact discParts_wrapKind (rotMapDisc_wrapKind Cat ws leg K legs (henv j).1 i tR tL j k _ ‹_›)
      · exact wrapKind_none Cat ws
  | transport p w inv => exact wrapKind_none Cat ws

/-- **The parts of every node have only bands and crossing wraps**, with any rule `rmd` at the maps of rotated forms
that keeps this, when the parts of the earlier nodes have only these. -/
theorem nodePartsWith_wrapKind (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (G : List ℕ)
    (rmd : Option (Disc Letter (Piece P)) → ℕ → ℕ → ℕ → ℕ → ℕ → Option (Disc Letter (Piece P)))
    (hrmd : ∀ dJ, (∀ d, dJ = some d → d.WrapsAll (𝐆)) → ∀ i tR tL j k Δ, rmd dJ i tR tL j k = some Δ →
      Δ.WrapsAll (𝐆))
    (env : ℕ → NodeParts P) (henv : ∀ j, (env j).WrapKind Cat ws) (i : ℕ) (e : ENode) :
    (nodePartsWith Cat ws leg K legs G rmd env i e).WrapKind Cat ws := by
  by_cases he : ∃ tR tL j k, e = .rotMap tR tL j k
  · obtain ⟨tR, tL, j, k, rfl⟩ := he
    rw [nodePartsWith_rotMap]
    split
    · exact discParts_wrapKind (hrmd _ (henv j).1 i tR tL j k _ ‹_›)
    · exact wrapKind_none Cat ws
  · push Not at he
    rw [nodePartsWith_of_ne Cat ws leg K legs G rmd env i e he]
    exact nodeParts_wrapKind Cat ws leg K legs G env henv i e

/-- **The parts of all nodes have only bands and crossing wraps**, with a rule `rmd` that keeps this, when those of
the earlier prefix have only these. -/
theorem partsFromWith_wrapKind (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (G : List ℕ)
    (rmd : Option (Disc Letter (Piece P)) → ℕ → ℕ → ℕ → ℕ → ℕ → Option (Disc Letter (Piece P)))
    (hrmd : ∀ dJ, (∀ d, dJ = some d → d.WrapsAll (𝐆)) → ∀ i tR tL j k Δ, rmd dJ i tR tL j k = some Δ →
      Δ.WrapsAll (𝐆)) :
    ∀ (i : ℕ) (acc : List (NodeParts P)) (es : List ENode), (∀ np ∈ acc, np.WrapKind Cat ws) →
      ∀ np ∈ partsFromWith Cat ws leg K legs G rmd i acc es, np.WrapKind Cat ws
  | _, acc, [], h => h
  | i, acc, e :: rest, h => by
      rw [partsFromWith]
      refine partsFromWith_wrapKind K legs G rmd hrmd (i + 1) _ rest ?_
      intro np hnp
      rcases List.mem_append.mp hnp with hnp | hnp
      · exact h np hnp
      · rw [List.mem_singleton] at hnp
        subst hnp
        refine nodePartsWith_wrapKind Cat ws leg K legs G rmd hrmd _ (fun j => ?_) i e
        rcases Nat.lt_or_ge j acc.length with hj | hj
        · rw [List.getD_eq_getElem _ _ hj]
          exact h _ (List.getElem_mem hj)
        · rw [List.getD_eq_default _ _ hj]
          exact wrapKind_none Cat ws

/-- **Every wrap of the disc of every node of a record, with the seams, is a band or a crossing wrap.** -/
theorem Record.discAt'_wrapKind (cands : Bool → List Letter) (K : RecordKit) (r : Record) (i : ℕ)
    {Δ : Disc Letter (Piece P)} (h : Record.discAt' Cat leg cands K r i = some Δ) :
    Δ.WrapsAll (PlusWrapKind Cat r.program) := by
  unfold Record.discAt' at h
  have hall := partsFromWith_wrapKind Cat r.program leg K (r.exprLegs K) (Record.gapPlan Cat K r)
    (rotMapDisc' Cat r.program leg cands K (r.exprLegs K))
    (fun dJ hJ i tR tL j k Δ hΔ => rotMapDisc'_wrapKind Cat r.program leg cands K (r.exprLegs K) hJ i tR tL j k Δ hΔ)
    0 [] r.exprs (fun _ h => by cases h)
  rcases Nat.lt_or_ge i (partsFrom' Cat r.program leg cands K (r.exprLegs K) (Record.gapPlan Cat K r) 0 []
      r.exprs).length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi] at h
    exact (hall _ (List.getElem_mem hi)).1 Δ h
  · rw [List.getD_eq_default _ _ hi] at h
    cases h

/-- **Every wrap of the family of the disc of a node, with the seams, is a band or a crossing wrap**: a wrap
`.wrap p Y χ d` of the family has the empty port and `χ = 1_Y`, or the shape of a crossing wrap. -/
theorem Record.discAt'_family_wrapKind (cands : Bool → List Letter) (K : RecordKit) (r : Record) (i : ℕ)
    {Δ : Disc Letter (Piece P)} (h : Record.discAt' Cat leg cands K r i = some Δ)
    {e : Disc Letter (Piece P) × List Step} (he : e ∈ Δ.family) {p Y : Word} {chi : Term Letter (Piece P)}
    {d : Disc Letter (Piece P)} (hw : e.1 = .wrap p Y chi d) :
    (p = [] ∧ chi = .ident Y) ∨ PlusCrossChiShape Cat r.program p chi Y :=
  (Record.discAt'_wrapKind Cat leg cands K r i h).family_wrap he hw

end SymPlGH.Paper.Section14Composite
