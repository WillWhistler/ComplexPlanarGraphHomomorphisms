module

public import SymPlGH.Paper.Section14CompositeRotationDiscSeam
public import SymPlGH.Paper.Section14CompositeInsertBlocks
public import SymPlGH.Paper.Section14CompositeDetachedDisc

/-!
# The family of discs of `D⁺` has no wire of a port bent into the front (Lemma 14.43)

The discs of the nodes of the expressions (`nodeParts`, with the seams `nodePartsWith`) are built by (C1), (C2), the
disc of a bend and pairings; a wire of a port is bent by a construction (C1), the cup beside the port and the disc
inside in its body. So no disc of the family is a wire of a port bent into the front (`Disc.bendFront`).

* `Disc.NoBendFront`, `Body.NoBendFront`: **no disc inside is a wire of a port bent into the front**;
* `Disc.NoBendFront.family`: every disc of the family has none, and `Disc.NoBendFront.ne_bendFront`: is not one;
* `Disc.NoBendFront.insertCups`, `wrapItems_noBendFront`, `rotMapDisc'_noBendFront`, `detachedDisc_noBendFront`:
  the constructions of the nodes keep it;
* `partsFromWith_noBendFront`, `Record.discAt'_noBendFront`: **the disc of every node, with the seams, has none**.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

section Generic

variable {W A : Type}

mutual
/-- **No disc inside is a wire of a port bent into the front** (`Disc.bendFront`). -/
def Disc.NoBendFront : Disc W A → Prop
  | .local _ _ b => Body.NoBendFront b
  | .wrap _ _ _ d => Disc.NoBendFront d
  | .bend _ => True
  | .pairing d _ _ _ _ => Disc.NoBendFront d
  | .bendFront _ _ _ => False

/-- No disc of a construction (C1) has a wire of a port bent into the front. -/
def Body.NoBendFront : Body W A → Prop
  | .nil => True
  | .disc d r => Disc.NoBendFront d ∧ Body.NoBendFront r
  | .leg _ r => Body.NoBendFront r
end

/-- A disc with no wire of a port bent into the front is not one. -/
theorem Disc.NoBendFront.ne_bendFront {Δ : Disc W A} (h : Δ.NoBendFront) (q : List W) (d : Disc W A) (X : List W) :
    Δ ≠ .bendFront q d X := by
  rintro rfl
  exact h

mutual
/-- **Every disc of the family of a disc with no wire of a port bent into the front has none.** -/
theorem Disc.NoBendFront.family : ∀ (Δ : Disc W A), Δ.NoBendFront → ∀ e ∈ Δ.family, e.1.NoBendFront
  | .local p none b, h, e, he => by
      simp only [Disc.family, List.mem_cons] at he
      rcases he with rfl | he
      · exact h
      · exact Body.NoBendFront.family b h e he
  | .local p (some l) b, h, e, he => by
      simp only [Disc.family, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e', he', rfl⟩
      · exact h
      · exact Body.NoBendFront.family b h e' he'
  | .wrap p X chi d, h, e, he => by
      simp only [Disc.family, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e', he', rfl⟩
      · exact h
      · exact Disc.NoBendFront.family d h e' he'
  | .bend x, _, e, he => by
      simp only [Disc.family, List.mem_singleton] at he
      subst he
      trivial
  | .pairing d L Y R pp, h, e, he => by
      simp only [Disc.family, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e', he', rfl⟩
      · exact h
      · exact Disc.NoBendFront.family d h e' he'
  | .bendFront _ _ _, h, _, _ => h.elim

/-- Every disc of the families of a construction (C1) with no wire of a port bent into the front has none. -/
theorem Body.NoBendFront.family : ∀ (b : Body W A), b.NoBendFront → ∀ e ∈ b.family, e.1.NoBendFront
  | .nil, _, e, he => by simp [Body.family] at he
  | .disc d r, h, e, he => by
      simp only [Body.family, List.mem_append, List.mem_map] at he
      rcases he with ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
      · exact Disc.NoBendFront.family d h.1 e' he'
      · exact Body.NoBendFront.family r h.2 e' he'
  | .leg w r, h, e, he => by
      simp only [Body.family, List.mem_map] at he
      obtain ⟨e', he', rfl⟩ := he
      exact Body.NoBendFront.family r h e' he'
end

/-- The discs and legs of two constructions (C1) with no wire of a port bent into the front have none. -/
theorem Body.NoBendFront.append : ∀ {b b' : Body W A}, b.NoBendFront → b'.NoBendFront → (b.append b').NoBendFront
  | .nil, _, _, h' => h'
  | .disc _ r, b', h, h' => ⟨h.1, Body.NoBendFront.append (b := r) (b' := b') h.2 h'⟩
  | .leg _ r, b', h, h' => Body.NoBendFront.append (b := r) (b' := b') h h'

variable (K : Kinds W A)

mutual
/-- **A cup placed in the front keeps the discs free of wires of a port bent into the front.** -/
theorem Disc.NoBendFront.insertCup : ∀ (Δ : Disc W A) (n : ℕ) (X : List W), Δ.NoBendFront →
    (Δ.insertCup K n X).NoBendFront
  | .local p lam b, n, X, h => by
      unfold Disc.insertCup
      split_ifs
      · exact ⟨trivial, h, trivial⟩
      · exact ⟨h, trivial, trivial⟩
      · exact Body.NoBendFront.insertCup b n X h
  | .wrap p Y chi d, n, X, h => by
      unfold Disc.insertCup
      split_ifs
      · exact ⟨trivial, h, trivial⟩
      · exact ⟨h, trivial, trivial⟩
      · exact Disc.NoBendFront.insertCup d _ X h
  | .bend Y, n, X, h => by
      unfold Disc.insertCup
      split_ifs
      · exact ⟨trivial, trivial, trivial⟩
      · exact ⟨trivial, trivial, trivial⟩
      · trivial
  | .pairing d L Y R pp, n, X, h => by
      unfold Disc.insertCup
      split_ifs
      · exact ⟨trivial, h, trivial⟩
      · exact ⟨h, trivial, trivial⟩
      · exact Disc.NoBendFront.insertCup d _ X h
      · exact Disc.NoBendFront.insertCup d _ X h
  | .bendFront _ _ _, _, _, h => h.elim

/-- A cup placed in the front of a construction (C1) keeps its discs free of wires of a port bent into the front. -/
theorem Body.NoBendFront.insertCup : ∀ (b : Body W A) (n : ℕ) (X : List W), b.NoBendFront →
    (b.insertCup K n X).NoBendFront
  | .nil, _, _, _ => ⟨trivial, trivial⟩
  | .disc d r, n, X, h => by
      unfold Body.insertCup
      split_ifs
      · exact ⟨Disc.NoBendFront.insertCup d n X h.1, h.2⟩
      · exact ⟨h.1, Body.NoBendFront.insertCup r _ X h.2⟩
  | .leg w r, n, X, h => by
      unfold Body.insertCup
      split_ifs
      · exact ⟨trivial, h⟩
      · exact Body.NoBendFront.insertCup r _ X h
end

/-- **The cups of the blocks of a string keep the disc free of wires of a port bent into the front.** -/
theorem Disc.NoBendFront.insertCups : ∀ (Δ : Disc W A) (n : ℕ) (Xs : List (List W)), Δ.NoBendFront →
    (Δ.insertCups K n Xs).NoBendFront
  | _, _, [], h => h
  | Δ, n, X :: Xs, h => Disc.NoBendFront.insertCups _ _ Xs (Disc.NoBendFront.insertCup K Δ n X h)

end Generic

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-! ## The constructions of the nodes -/

/-- The parts of a node have no wire of a port bent into the front: neither its disc nor its body. -/
def NodeParts.NoBendFront (np : NodeParts P) : Prop :=
  (∀ d, np.disc = some d → d.NoBendFront) ∧ ∀ b, np.body = some b → b.NoBendFront

theorem noBendFront_none : NodeParts.NoBendFront (⟨none, none, none⟩ : NodeParts P) :=
  ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩

theorem discParts_noBendFront {d : Disc Letter (Piece P)} (h : d.NoBendFront) : (discParts d).NoBendFront :=
  ⟨fun _ e => (by cases e; exact h), fun _ e => (by cases e; exact ⟨h, trivial⟩)⟩

theorem localParts_noBendFront (x : CExpr P.R.signature) (U V : Word) : (localParts x U V).NoBendFront :=
  ⟨fun _ e => (by cases e; exact trivial), fun _ e => (by cases e; exact ⟨trivial, trivial⟩)⟩

theorem wrapItems_noBendFront : ∀ (Δ : Disc Letter (Piece P)) (l : List Item), Δ.NoBendFront →
    (wrapItems Cat ws Δ l).NoBendFront
  | _, [], h => h
  | _, _ :: rest, h => wrapItems_noBendFront _ rest h

theorem compParts_noBendFront {na nm : NodeParts P} (hm : nm.NoBendFront) : (compParts Cat ws na nm).NoBendFront := by
  unfold compParts
  split
  · rename_i l b _ hb
    split_ifs
    · exact discParts_noBendFront (hm.2 b hb)
    · exact noBendFront_none
  · exact noBendFront_none

theorem regroupParts_noBendFront {na nb : NodeParts P} (ha : na.NoBendFront) (hb : nb.NoBendFront)
    (T : Option (List Item)) : (regroupParts Cat ws na nb T).NoBendFront := by
  unfold regroupParts
  rcases hd : na.disc with _ | Δ <;> rcases hp : nb.port with _ | t <;> rcases T with _ | T <;>
    simp only [] <;> first
      | exact compParts_noBendFront Cat ws hb
      | (split_ifs
         · exact discParts_noBendFront (ha.1 Δ hd)
         · exact compParts_noBendFront Cat ws hb)

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

section Rot

variable {Cat ws}

theorem inclR_noBendFront (oR oL : Option (RotSide P)) {Δ : Disc Letter (Piece P)} (h : Δ.NoBendFront) :
    (inclR oR oL Δ).NoBendFront := by
  cases oR <;> simp only [inclR] <;> first | exact h | exact ⟨h, trivial⟩

theorem inclL_noBendFront (oR oL : Option (RotSide P)) {Δ : Disc Letter (Piece P)} (h : Δ.NoBendFront) :
    (inclL Cat oR oL Δ).NoBendFront := by
  cases oL <;> simp only [inclL] <;> first | exact h | exact ⟨h, trivial⟩

theorem adjL_noBendFront (oR oL : Option (RotSide P)) {Δ : Disc Letter (Piece P)} (h : Δ.NoBendFront) :
    (adjL Cat oR oL Δ).NoBendFront := by
  cases oL <;> simp only [adjL] <;> first | exact h | exact ⟨h, trivial⟩

theorem adjR_noBendFront (oR oL : Option (RotSide P)) {Δ : Disc Letter (Piece P)} (h : Δ.NoBendFront) :
    (adjR Cat oR oL Δ).NoBendFront := by
  cases oR <;> simp only [adjR] <;> first | exact h | exact ⟨h, trivial⟩

theorem seamDisc_noBendFront (oR oL : Option (RotSide P)) (ss : Option (RotSide P) × Option (RotSide P))
    {Δ : Disc Letter (Piece P)} (h : Δ.NoBendFront) : (seamDisc Cat oR oL ss Δ).NoBendFront := by
  obtain ⟨sR, sL⟩ := ss
  unfold seamDisc
  refine adjL_noBendFront _ _ (inclL_noBendFront _ _ ?_)
  cases sR <;> simp only [seamAdjR, seamInclR] <;> first | exact h | exact ⟨⟨h, trivial⟩, trivial⟩

end Rot

theorem rotWraps'_noBendFront (oR oL : Option (RotSide P)) :
    ∀ (ss : List (Option (RotSide P) × Option (RotSide P))) (D : List (ℕ × Bool)) (Δ : Disc Letter (Piece P)),
      Δ.NoBendFront → (rotWraps' Cat ws oR oL ss D Δ).NoBendFront
  | _, [], _, h => h
  | _, [_], _, h => h
  | ss, _ :: q' :: rest, Δ, h =>
      seamDisc_noBendFront oR oL _ (rotWraps'_noBendFront oR oL ss.tail (q' :: rest) Δ h)

theorem rotWraps_noBendFront (oR oL : Option (RotSide P)) :
    ∀ (D : List (ℕ × Bool)) (Δ : Disc Letter (Piece P)), Δ.NoBendFront → (rotWraps Cat ws oR oL D Δ).NoBendFront
  | [], _, h => h
  | _ :: rest, Δ, h => rotWraps_noBendFront oR oL rest Δ h

theorem rotMapDisc'_noBendFront (cands : Bool → List Letter) (K : RecordKit)
    (legs : ℕ → Option (List Item × List Item)) {dJ : Option (Disc Letter (Piece P))}
    (hJ : ∀ d, dJ = some d → d.NoBendFront) (i tR tL j k : ℕ) :
    ∀ Δ, rotMapDisc' Cat ws leg cands K legs dJ i tR tL j k = some Δ → Δ.NoBendFront := by
  intro Δ hΔ
  unfold rotMapDisc' at hΔ
  split at hΔ
  · split at hΔ
    · split_ifs at hΔ
      · split at hΔ
        · obtain ⟨ss, -, rfl⟩ := Option.map_eq_some_iff.mp hΔ
          exact inclR_noBendFront _ _ (inclL_noBendFront _ _ (rotWraps'_noBendFront Cat ws _ _ _ _ _
            (adjL_noBendFront _ _ (adjR_noBendFront _ _ (hJ _ rfl)))))
        · cases hΔ
    · cases hΔ
  · cases hΔ

theorem rotMapDisc_noBendFront (K : RecordKit) (legs : ℕ → Option (List Item × List Item))
    {dJ : Option (Disc Letter (Piece P))} (hJ : ∀ d, dJ = some d → d.NoBendFront) (i tR tL j k : ℕ) :
    ∀ Δ, rotMapDisc Cat ws leg K legs dJ i tR tL j k = some Δ → Δ.NoBendFront := by
  intro Δ hΔ
  unfold rotMapDisc at hΔ
  split at hΔ
  · split at hΔ
    · split_ifs at hΔ
      · split at hΔ
        · cases hΔ
          exact inclR_noBendFront _ _ (inclL_noBendFront _ _ (rotWraps_noBendFront Cat ws _ _ _ _
            (adjL_noBendFront _ _ (adjR_noBendFront _ _ (hJ _ rfl)))))
        · cases hΔ
    · cases hΔ
  · cases hΔ

/-! ## The detached trees -/

theorem crossWraps_noBendFront (s : Bool) :
    ∀ (rs : List (ℕ × Bool)) (D : Disc Letter (Piece P)), D.NoBendFront → (crossWraps Cat ws s rs D).NoBendFront
  | [], _, h => h
  | _ :: rest, D, h => crossWraps_noBendFront s rest D h

theorem detRead_noBendFront (i : ℕ) (s : Bool) (k : ℕ) :
    ∀ (d p j : ℕ) (G : List ℕ) (D : Disc Letter (Piece P)), detRead Cat ws leg i s k d p j G = some D →
      D.NoBendFront
  | 0, p, j, G, D, h => by
      obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.mp h
      trivial
  | d + 1, p, j, G, D, h => by
      simp only [detRead, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨xz, -, D', hD', rfl⟩ := h
      exact crossWraps_noBendFront Cat ws s _ _ (detRead_noBendFront i s k d _ j _ D' hD')

mutual
theorem detTree_noBendFront (i : ℕ) (s : Bool) :
    ∀ (t : RTree) (j : ℕ) (G : List ℕ) (D : Disc Letter (Piece P) × ℕ), detTree Cat ws leg i s t j G = some D →
      D.1.NoBendFront
  | .equality cs, j, G, D, h => detForest_noBendFront i s cs j G D h
  | .crossing _ p inv c, j, G, D, h => by
      simp only [detTree, Option.map_eq_some_iff] at h
      obtain ⟨dc, hdc, rfl⟩ := h
      exact crossWraps_noBendFront Cat ws s _ _ (detTree_noBendFront i s c j _ dc hdc)
  | .readout _ k p d, j, G, D, h => by
      simp only [detTree, Option.map_eq_some_iff] at h
      obtain ⟨D', hD', rfl⟩ := h
      exact detRead_noBendFront Cat ws leg i s k d p j G D' hD'
  | .corner _, _, _, _, h => by simp [detTree] at h

theorem detForest_noBendFront (i : ℕ) (s : Bool) :
    ∀ (cs : RForest) (j : ℕ) (G : List ℕ) (D : Disc Letter (Piece P) × ℕ), detForest Cat ws leg i s cs j G = some D →
      D.1.NoBendFront
  | .nil, _, _, _, h => by simp [detForest] at h
  | .cons t .nil, j, G, D, h => detTree_noBendFront i s t j G D h
  | .cons t (.cons t' rest), j, G, D, h => by
      simp only [detForest, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨dup, -, tj, htj, rj, hrj, rfl⟩ := h
      exact ⟨detForest_noBendFront i s (.cons t' rest) tj.2 G rj hrj, detTree_noBendFront i s t (j + 1) _ tj htj,
        trivial⟩
end

theorem detachedDisc_noBendFront (i : ℕ) (m : Letter) (t : RTree) (G : List ℕ) :
    ∀ D, detachedDisc Cat ws leg i m t G = some D → D.NoBendFront := by
  intro D h
  simp only [detachedDisc, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨incl, -, one, -, dt, hdt, two, -, rfl⟩ := h
  exact ⟨detTree_noBendFront Cat ws leg i _ t 2 G dt hdt, trivial⟩

/-! ## The parts of the nodes -/

/-- **The parts of every node have no wire of a port bent into the front** when the parts of the earlier nodes have
none. -/
theorem nodeParts_noBendFront (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (G : List ℕ)
    (env : ℕ → NodeParts P) (henv : ∀ j, (env j).NoBendFront) (i : ℕ) (e : ENode) :
    (nodeParts Cat ws leg K legs G env i e).NoBendFront := by
  cases e with
  | fixed t s g =>
      simp only [nodeParts]
      split
      · exact localParts_noBendFront _ _ _
      · exact noBendFront_none
  | fixedMap t s g =>
      simp only [nodeParts]
      split
      · exact localParts_noBendFront _ _ _
      · exact noBendFront_none
  | cup p => exact ⟨fun _ h => (by cases h; trivial), fun _ h => (by cases h; exact ⟨trivial, trivial⟩)⟩
  | ident p => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h; trivial)⟩
  | juxt a b =>
      refine ⟨fun d h => ?_, fun d h => ?_⟩
      · simp only [nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨da, hda, db, hdb, rfl⟩ := h
        exact ⟨(henv a).1 da hda, (henv b).1 db hdb, trivial⟩
      · simp only [nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨ba, hba, bb, hbb, rfl⟩ := h
        exact Body.NoBendFront.append ((henv a).2 ba hba) ((henv b).2 bb hbb)
  | mtensor a b =>
      refine ⟨fun d h => ?_, fun d h => ?_⟩
      · simp only [nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨da, hda, db, hdb, rfl⟩ := h
        exact ⟨(henv a).1 da hda, (henv b).1 db hdb, trivial⟩
      · simp only [nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨ba, hba, bb, hbb, rfl⟩ := h
        exact Body.NoBendFront.append ((henv a).2 ba hba) ((henv b).2 bb hbb)
  | placeCup p a n =>
      simp only [nodeParts]
      split
      · refine ⟨fun d h => ?_, fun d h => ?_⟩
        · obtain ⟨da, hda, rfl⟩ := Option.map_eq_some_iff.mp h
          exact Disc.NoBendFront.insertCups _ _ _ _ ((henv a).1 da hda)
        · obtain ⟨da, hda, rfl⟩ := Option.map_eq_some_iff.mp h
          exact ⟨Disc.NoBendFront.insertCups _ _ _ _ ((henv a).1 da hda), trivial⟩
      · exact noBendFront_none
  | rotate a k =>
      simp only [nodeParts]
      split
      · exact discParts_noBendFront (wrapItems_noBendFront Cat ws _ _ ((henv a).1 _ ‹_›))
      · exact noBendFront_none
  | close a n p =>
      simp only [nodeParts]
      split
      · refine discParts_noBendFront ?_
        unfold Disc.NoBendFront
        exact (henv a).1 _ ‹_›
      · exact noBendFront_none
  | apply m a => exact compParts_noBendFront Cat ws (henv m)
  | scalar c a => exact henv a
  | mcomp a b => exact regroupParts_noBendFront Cat ws (henv a) (henv b) _
  | bend a n =>
      simp only [nodeParts]
      split
      · exact discParts_noBendFront ⟨(henv a).1 _ ‹_›, trivial⟩
      · exact noBendFront_none
  | detached t w =>
      simp only [nodeParts]
      split
      · split
        · exact discParts_noBendFront (detachedDisc_noBendFront Cat ws leg i _ t G _ ‹_›)
        · exact noBendFront_none
      · exact noBendFront_none
  | rotMap tR tL j k =>
      simp only [nodeParts]
      split
      · exact discParts_noBendFront (rotMapDisc_noBendFront Cat ws leg K legs (henv j).1 i tR tL j k _ ‹_›)
      · exact noBendFront_none
  | transport p w inv => exact noBendFront_none

/-- **The parts of every node have no wire of a port bent into the front**, with any rule `rmd` at the maps of rotated
forms that keeps it, when the parts of the earlier nodes have none. -/
theorem nodePartsWith_noBendFront (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (G : List ℕ)
    (rmd : Option (Disc Letter (Piece P)) → ℕ → ℕ → ℕ → ℕ → ℕ → Option (Disc Letter (Piece P)))
    (hrmd : ∀ dJ, (∀ d, dJ = some d → d.NoBendFront) → ∀ i tR tL j k Δ, rmd dJ i tR tL j k = some Δ → Δ.NoBendFront)
    (env : ℕ → NodeParts P) (henv : ∀ j, (env j).NoBendFront) (i : ℕ) (e : ENode) :
    (nodePartsWith Cat ws leg K legs G rmd env i e).NoBendFront := by
  by_cases he : ∃ tR tL j k, e = .rotMap tR tL j k
  · obtain ⟨tR, tL, j, k, rfl⟩ := he
    rw [nodePartsWith_rotMap]
    split
    · exact discParts_noBendFront (hrmd _ (henv j).1 i tR tL j k _ ‹_›)
    · exact noBendFront_none
  · push Not at he
    rw [nodePartsWith_of_ne Cat ws leg K legs G rmd env i e he]
    exact nodeParts_noBendFront Cat ws leg K legs G env henv i e

/-- **The parts of all nodes have no wire of a port bent into the front**, with a rule `rmd` that keeps it, when those
of the earlier prefix have none. -/
theorem partsFromWith_noBendFront (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (G : List ℕ)
    (rmd : Option (Disc Letter (Piece P)) → ℕ → ℕ → ℕ → ℕ → ℕ → Option (Disc Letter (Piece P)))
    (hrmd : ∀ dJ, (∀ d, dJ = some d → d.NoBendFront) → ∀ i tR tL j k Δ, rmd dJ i tR tL j k = some Δ → Δ.NoBendFront) :
    ∀ (i : ℕ) (acc : List (NodeParts P)) (es : List ENode), (∀ np ∈ acc, np.NoBendFront) →
      ∀ np ∈ partsFromWith Cat ws leg K legs G rmd i acc es, np.NoBendFront
  | _, acc, [], h => h
  | i, acc, e :: rest, h => by
      rw [partsFromWith]
      refine partsFromWith_noBendFront K legs G rmd hrmd (i + 1) _ rest ?_
      intro np hnp
      rcases List.mem_append.mp hnp with hnp | hnp
      · exact h np hnp
      · rw [List.mem_singleton] at hnp
        subst hnp
        refine nodePartsWith_noBendFront Cat ws leg K legs G rmd hrmd _ (fun j => ?_) i e
        rcases Nat.lt_or_ge j acc.length with hj | hj
        · rw [List.getD_eq_getElem _ _ hj]
          exact h _ (List.getElem_mem hj)
        · rw [List.getD_eq_default _ _ hj]
          exact noBendFront_none

/-- **The disc of every node of a record, with the seams, has no wire of a port bent into the front.** -/
theorem Record.discAt'_noBendFront (cands : Bool → List Letter) (K : RecordKit) (r : Record) (i : ℕ)
    {Δ : Disc Letter (Piece P)} (h : Record.discAt' Cat leg cands K r i = some Δ) : Δ.NoBendFront := by
  unfold Record.discAt' at h
  have hall := partsFromWith_noBendFront Cat r.program leg K (r.exprLegs K) (Record.gapPlan Cat K r)
    (rotMapDisc' Cat r.program leg cands K (r.exprLegs K))
    (fun dJ hJ i tR tL j k Δ hΔ => rotMapDisc'_noBendFront Cat r.program leg cands K (r.exprLegs K) hJ i tR tL j k Δ hΔ)
    0 [] r.exprs (fun _ h => by cases h)
  rcases Nat.lt_or_ge i (partsFrom' Cat r.program leg cands K (r.exprLegs K) (Record.gapPlan Cat K r) 0 []
      r.exprs).length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi] at h
    exact (hall _ (List.getElem_mem hi)).1 Δ h
  · rw [List.getD_eq_default _ _ hi] at h
    cases h

end SymPlGH.Paper.Section14Composite

