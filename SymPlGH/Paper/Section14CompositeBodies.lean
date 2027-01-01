module

public import SymPlGH.Paper.Section14CompositePorts

/-!
# The constructions (C1) of the family are bounded (Section 14.10, Lemma 14.43, 'A port is bounded')

A cup placed in a front adds a disc to a construction (C1) only between two legs of `Λ`, by cutting a string of legs
(`Body.insertCup`); a later cup at the same place goes into the disc of the bend that was added. So the number of
the discs of a construction and its room for further cuts (`Body.cutRoom`, the places between two letters of a string
of legs and at its end before a further string of legs) together do not grow (`Body.counts_insertCup`), and so for
the strings of legs. Hence every construction (C1) of the family of the disc of a node has at most `d + ℓ` discs
and `k + ℓ` strings of legs, for `d`, `k` and `ℓ` the discs, strings of legs and letters of legs of the constructions of
the discs of the nodes (`Record.familyBodies_bounded`). The inclusions of the disc of the map of a rotated form and
their adjoints have one disc and no legs (`bodiesIn_rotDisc`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

section Generic

variable {W A : Type} (K : Kinds W A)

/-- The places of a string of legs `w` before the rest `r` at which a cup cuts it: between two of its letters, and
at its end when the rest starts with a string of legs or is empty. -/
def legRoom (w : List W) (r : Body W A) : ℕ := if w.length = 0 then 0 else w.length - 1 + (if r.headLeg then 1 else 0)

/-- **The room for cuts** of a construction (C1). -/
def Body.cutRoom : Body W A → ℕ
  | .nil => 0
  | .disc _ r => r.cutRoom
  | .leg w r => legRoom w r + r.cutRoom

/-- The number of the strings of legs of a construction (C1). -/
def Body.legStrings : Body W A → ℕ
  | .nil => 0
  | .disc _ r => r.legStrings
  | .leg _ r => r.legStrings + 1

/-- The number of the letters of the legs of a construction (C1). -/
def Body.legLetters : Body W A → ℕ
  | .nil => 0
  | .disc _ r => r.legLetters
  | .leg w r => w.length + r.legLetters

theorem Body.cutRoom_le_legLetters : ∀ b : Body W A, b.cutRoom ≤ b.legLetters
  | .nil => le_rfl
  | .disc _ r => Body.cutRoom_le_legLetters r
  | .leg w r => by
      have := Body.cutRoom_le_legLetters r
      simp only [Body.cutRoom, Body.legLetters, legRoom]
      split_ifs <;> omega

theorem Body.front_ne_nil {b : Body W A} {n : ℕ} (h : n < (Body.front K b).length) : b ≠ .nil := by
  rintro rfl; simp [Body.front] at h

/-- **A cup placed inside the front of a construction (C1)**: the discs and the room for cuts together do not grow,
nor do the strings of legs and the room. -/
theorem Body.counts_insertCup : ∀ (b : Body W A) (n : ℕ) (X : List W), 1 ≤ n → n < (Body.front K b).length →
    (b.insertCup K n X).discs + (b.insertCup K n X).cutRoom ≤ b.discs + b.cutRoom ∧
      (b.insertCup K n X).legStrings + (b.insertCup K n X).cutRoom ≤ b.legStrings + b.cutRoom
  | .nil, _, _, _, h => by simp [Body.front] at h
  | .disc d r, n, X, h1, h2 => by
      unfold Body.insertCup
      split_ifs with h
      · simp [Body.discs, Body.cutRoom, Body.legStrings]
      · simp only [Body.front, List.length_append] at h2
        have := Body.counts_insertCup r (n - (Disc.front K d).length) X (by omega) (by omega)
        simp only [Body.discs, Body.cutRoom, Body.legStrings]
        omega
  | .leg w r, n, X, h1, h2 => by
      unfold Body.insertCup
      split_ifs with h
      · have hn : n ≤ w.length := by rcases h with h | h <;> omega
        have ht : (w.take n).length = n := by simp [hn]
        have hd : (w.drop n).length = w.length - n := by simp
        simp only [Body.discs, Body.cutRoom, Body.legStrings]
        unfold legRoom
        rw [ht, hd]
        simp only [show (Body.disc (Disc.bend X) (Body.leg (w.drop n) r) : Body W A).headLeg = false from rfl]
        generalize w.length = L at *
        generalize r.discs = a at *
        generalize r.cutRoom = c at *
        generalize r.legStrings = g at *
        cases hr : r.headLeg <;> simp only [hr, Bool.false_eq_true, and_false, or_false, and_true] at h ⊢ <;>
          split_ifs <;> first | contradiction | omega
      · simp only [Body.front, List.length_append] at h2
        by_cases h0 : n = w.length
        · have hr : r.headLeg = false := by
            cases hh : r.headLeg
            · rfl
            · exact absurd (Or.inr ⟨h0, hh⟩) h
          cases r with
          | nil => simp [Body.headLeg] at hr
          | leg _ _ => simp [Body.headLeg] at hr
          | disc d r' =>
              rw [h0, Nat.sub_self]
              unfold Body.insertCup
              rw [if_pos (Nat.zero_le _)]
              simp [Body.discs, Body.cutRoom, Body.legStrings, legRoom, Body.headLeg]
        · have hne : r ≠ .nil := Body.front_ne_nil K (n := n - w.length) (by omega)
          have := Body.counts_insertCup r (n - w.length) X (by omega) (by omega)
          simp only [Body.discs, Body.cutRoom, Body.legStrings, legRoom, Body.headLeg_insertCup (K := K) r _ X hne]
          omega

variable (D B : ℕ)

/-- **A bounded construction (C1)**: its discs with its room for cuts at most `D`, its strings of legs with the room
at most `B`. -/
def Body.Small (b : Body W A) : Prop := b.discs + b.cutRoom ≤ D ∧ b.legStrings + b.cutRoom ≤ B

/-- The construction of a disc of the family, if it is one (C1), is bounded. -/
def Disc.SmallSelf : Disc W A → Prop
  | .local _ _ b => Body.Small D B b
  | _ => True

/-- Every disc of the family of a disc has a bounded construction. -/
def Disc.BodiesIn (Δ : Disc W A) : Prop := ∀ e ∈ Δ.family, Disc.SmallSelf D B e.1

/-- Every disc of the families of the discs of a construction (C1) has a bounded construction. -/
def Body.BodiesIn (b : Body W A) : Prop := ∀ e ∈ b.family, Disc.SmallSelf D B e.1

variable {D B}

theorem bodiesIn_map {l : List (Disc W A × List Step)} {f : List Step → List Step}
    (h : ∀ e ∈ l, Disc.SmallSelf D B e.1) : ∀ e ∈ l.map (fun e => (e.1, f e.2)), Disc.SmallSelf D B e.1 := by
  intro e he
  simp only [List.mem_map] at he
  obtain ⟨e', h', rfl⟩ := he
  exact h e' h'

theorem bodiesIn_of_map {l : List (Disc W A × List Step)} {f : List Step → List Step}
    (h : ∀ e ∈ l.map (fun e => (e.1, f e.2)), Disc.SmallSelf D B e.1) : ∀ e ∈ l, Disc.SmallSelf D B e.1 :=
  fun e he => h (e.1, f e.2) (List.mem_map.mpr ⟨e, he, rfl⟩)

theorem Body.bodiesIn_nil : Body.BodiesIn D B (.nil : Body W A) := fun e he => by simp [Body.family] at he

theorem Body.bodiesIn_disc {d : Disc W A} {r : Body W A} :
    Body.BodiesIn D B (.disc d r) ↔ Disc.BodiesIn D B d ∧ Body.BodiesIn D B r := by
  unfold Body.BodiesIn Disc.BodiesIn
  simp only [Body.family, List.mem_append]
  exact ⟨fun h => ⟨bodiesIn_of_map fun e he => h e (Or.inl he), bodiesIn_of_map fun e he => h e (Or.inr he)⟩,
    fun h e he => he.elim (bodiesIn_map h.1 e) (bodiesIn_map h.2 e)⟩

theorem Body.bodiesIn_leg {w : List W} {r : Body W A} : Body.BodiesIn D B (.leg w r) ↔ Body.BodiesIn D B r := by
  unfold Body.BodiesIn
  simp only [Body.family]
  exact ⟨bodiesIn_of_map, bodiesIn_map⟩

theorem Disc.bodiesIn_local {p : List W} {lam : Option (Term W A)} {b : Body W A} :
    Disc.BodiesIn D B (.local p lam b) ↔ Body.Small D B b ∧ Body.BodiesIn D B b := by
  unfold Disc.BodiesIn Body.BodiesIn
  cases lam with
  | none =>
      simp only [Disc.family, List.mem_cons, forall_eq_or_imp, Disc.SmallSelf]
  | some l =>
      simp only [Disc.family, List.mem_cons, forall_eq_or_imp, Disc.SmallSelf]
      exact and_congr_right fun _ => ⟨bodiesIn_of_map, bodiesIn_map⟩

theorem Disc.bodiesIn_wrap {p X : List W} {chi : Term W A} {d : Disc W A} :
    Disc.BodiesIn D B (.wrap p X chi d) ↔ Disc.BodiesIn D B d := by
  unfold Disc.BodiesIn
  simp only [Disc.family, List.mem_cons, forall_eq_or_imp, Disc.SmallSelf, true_and]
  exact ⟨bodiesIn_of_map, bodiesIn_map⟩

theorem Disc.bodiesIn_bend {X : List W} : Disc.BodiesIn D B (.bend X : Disc W A) := by
  unfold Disc.BodiesIn
  simp [Disc.family, Disc.SmallSelf]

theorem Disc.bodiesIn_pairing {d : Disc W A} {L Y R : List W} {pp : A} :
    Disc.BodiesIn D B (.pairing d L Y R pp) ↔ Disc.BodiesIn D B d := by
  unfold Disc.BodiesIn
  simp only [Disc.family, List.mem_cons, forall_eq_or_imp, Disc.SmallSelf, true_and]
  exact ⟨bodiesIn_of_map, bodiesIn_map⟩

theorem Disc.bodiesIn_bendFront {q X : List W} {d : Disc W A} :
    Disc.BodiesIn D B (.bendFront q d X) ↔ Disc.BodiesIn D B d := by
  unfold Disc.BodiesIn
  simp only [Disc.family, List.mem_cons, forall_eq_or_imp, Disc.SmallSelf, true_and]
  exact ⟨bodiesIn_of_map (f := fun p => Step.compR :: Step.tens_l :: p),
    bodiesIn_map (f := fun p => Step.compR :: Step.tens_l :: p)⟩

theorem Body.bodiesIn_append : ∀ a b : Body W A, Body.BodiesIn D B (a.append b) ↔ Body.BodiesIn D B a ∧ Body.BodiesIn D B b
  | .nil, b => by simp [Body.append, Body.bodiesIn_nil]
  | .disc d r, b => by
      rw [Body.append, Body.bodiesIn_disc, Body.bodiesIn_disc, Body.bodiesIn_append r b, and_assoc]
  | .leg w r, b => by
      rw [Body.append, Body.bodiesIn_leg, Body.bodiesIn_leg, Body.bodiesIn_append r b]

/-- The construction (C1) that joins a disc with the disc of a bend is bounded. -/
theorem small_two (hD : 2 ≤ D) (d d' : Disc W A) : Body.Small D B (.disc d (.disc d' .nil)) := by
  simp only [Body.Small, Body.discs, Body.cutRoom, Body.legStrings]; omega

variable (D B)

mutual
/-- **A cup placed in a front keeps the constructions (C1) of the family bounded.** -/
theorem Disc.bodiesIn_insertCup (hD : 2 ≤ D) : ∀ (Δ : Disc W A) (n : ℕ) (X : List W), Disc.BodiesIn D B Δ →
    Disc.BodiesIn D B (Δ.insertCup K n X)
  | .local p lam b, n, X, h => by
      unfold Disc.insertCup
      split_ifs with h1 h2
      · exact Disc.bodiesIn_local.mpr ⟨small_two hD _ _, Body.bodiesIn_disc.mpr ⟨Disc.bodiesIn_bend,
          Body.bodiesIn_disc.mpr ⟨h, Body.bodiesIn_nil⟩⟩⟩
      · exact Disc.bodiesIn_local.mpr ⟨small_two hD _ _, Body.bodiesIn_disc.mpr ⟨h,
          Body.bodiesIn_disc.mpr ⟨Disc.bodiesIn_bend, Body.bodiesIn_nil⟩⟩⟩
      · obtain ⟨hs, hb⟩ := Disc.bodiesIn_local.mp h
        have hf : n < (Body.front K b).length := by
          simp only [Disc.front] at h2; omega
        have c := Body.counts_insertCup K b n X (by omega) hf
        exact Disc.bodiesIn_local.mpr ⟨⟨by have := hs.1; omega, by have := hs.2; omega⟩,
          Body.bodiesIn_insertCup hD b n X hb⟩
  | .wrap p Y chi d, n, X, h => by
      unfold Disc.insertCup
      split_ifs
      · exact Disc.bodiesIn_local.mpr ⟨small_two hD _ _, Body.bodiesIn_disc.mpr ⟨Disc.bodiesIn_bend,
          Body.bodiesIn_disc.mpr ⟨h, Body.bodiesIn_nil⟩⟩⟩
      · exact Disc.bodiesIn_local.mpr ⟨small_two hD _ _, Body.bodiesIn_disc.mpr ⟨h,
          Body.bodiesIn_disc.mpr ⟨Disc.bodiesIn_bend, Body.bodiesIn_nil⟩⟩⟩
      · exact Disc.bodiesIn_wrap.mpr (Disc.bodiesIn_insertCup hD d _ X (Disc.bodiesIn_wrap.mp h))
  | .bend Y, n, X, h => by
      unfold Disc.insertCup
      split_ifs
      · exact Disc.bodiesIn_local.mpr ⟨small_two hD _ _, Body.bodiesIn_disc.mpr ⟨Disc.bodiesIn_bend,
          Body.bodiesIn_disc.mpr ⟨h, Body.bodiesIn_nil⟩⟩⟩
      · exact Disc.bodiesIn_local.mpr ⟨small_two hD _ _, Body.bodiesIn_disc.mpr ⟨h,
          Body.bodiesIn_disc.mpr ⟨Disc.bodiesIn_bend, Body.bodiesIn_nil⟩⟩⟩
      · exact Disc.bodiesIn_wrap.mpr Disc.bodiesIn_bend
  | .pairing d L Y R pp, n, X, h => by
      have hd := Disc.bodiesIn_pairing.mp h
      unfold Disc.insertCup
      split_ifs
      · exact Disc.bodiesIn_local.mpr ⟨small_two hD _ _, Body.bodiesIn_disc.mpr ⟨Disc.bodiesIn_bend,
          Body.bodiesIn_disc.mpr ⟨h, Body.bodiesIn_nil⟩⟩⟩
      · exact Disc.bodiesIn_local.mpr ⟨small_two hD _ _, Body.bodiesIn_disc.mpr ⟨h,
          Body.bodiesIn_disc.mpr ⟨Disc.bodiesIn_bend, Body.bodiesIn_nil⟩⟩⟩
      · exact Disc.bodiesIn_pairing.mpr (Disc.bodiesIn_insertCup hD d n X hd)
      · exact Disc.bodiesIn_pairing.mpr (Disc.bodiesIn_insertCup hD d _ X hd)
  | .bendFront q d Y, n, X, h => by
      unfold Disc.insertCup
      split_ifs
      · exact Disc.bodiesIn_local.mpr ⟨small_two hD _ _, Body.bodiesIn_disc.mpr ⟨Disc.bodiesIn_bend,
          Body.bodiesIn_disc.mpr ⟨h, Body.bodiesIn_nil⟩⟩⟩
      · exact Disc.bodiesIn_local.mpr ⟨small_two hD _ _, Body.bodiesIn_disc.mpr ⟨h,
          Body.bodiesIn_disc.mpr ⟨Disc.bodiesIn_bend, Body.bodiesIn_nil⟩⟩⟩
      · exact Disc.bodiesIn_bendFront.mpr (Disc.bodiesIn_insertCup hD d n X (Disc.bodiesIn_bendFront.mp h))

theorem Body.bodiesIn_insertCup (hD : 2 ≤ D) : ∀ (b : Body W A) (n : ℕ) (X : List W), Body.BodiesIn D B b →
    Body.BodiesIn D B (b.insertCup K n X)
  | .nil, _, X, _ => by
      unfold Body.insertCup
      exact Body.bodiesIn_disc.mpr ⟨Disc.bodiesIn_bend, Body.bodiesIn_nil⟩
  | .disc d r, n, X, h => by
      have h' := Body.bodiesIn_disc.mp h
      unfold Body.insertCup
      split_ifs
      · exact Body.bodiesIn_disc.mpr ⟨Disc.bodiesIn_insertCup hD d n X h'.1, h'.2⟩
      · exact Body.bodiesIn_disc.mpr ⟨h'.1, Body.bodiesIn_insertCup hD r _ X h'.2⟩
  | .leg w r, n, X, h => by
      have h' := Body.bodiesIn_leg.mp h
      unfold Body.insertCup
      split_ifs
      · exact Body.bodiesIn_leg.mpr (Body.bodiesIn_disc.mpr ⟨Disc.bodiesIn_bend, Body.bodiesIn_leg.mpr h'⟩)
      · exact Body.bodiesIn_leg.mpr (Body.bodiesIn_insertCup hD r _ X h')
end

theorem Disc.bodiesIn_insertCups (hD : 2 ≤ D) : ∀ (Δ : Disc W A) (n : ℕ) (Xs : List (List W)),
    Disc.BodiesIn D B Δ → Disc.BodiesIn D B (Δ.insertCups K n Xs)
  | Δ, _, [], h => h
  | Δ, n, X :: Xs, h => Disc.bodiesIn_insertCups hD _ _ Xs (Disc.bodiesIn_insertCup K D B hD Δ n X h)

end Generic

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

theorem bodiesIn_wrapItems {D B : ℕ} : ∀ (Δ : Disc Letter (Piece P)) (l : List Item),
    Disc.BodiesIn D B Δ → Disc.BodiesIn D B (wrapItems Cat ws Δ l)
  | _, [], h => h
  | Δ, _ :: rest, h => bodiesIn_wrapItems _ rest (Disc.bodiesIn_wrap.mpr h)

theorem bodiesIn_of_disc {D B : ℕ} {np : NodeParts P} {Δ : Disc Letter (Piece P)} (hd : np.disc = some Δ)
    (hb : np.body = some (.disc Δ .nil)) (h : Disc.BodiesIn D B Δ) :
    (∀ Δ', np.disc = some Δ' → Disc.BodiesIn D B Δ') ∧ (∀ b, np.body = some b → Body.BodiesIn D B b) := by
  refine ⟨fun Δ' e => ?_, fun b e => ?_⟩
  · rw [hd] at e; cases e; exact h
  · rw [hb] at e; cases e; exact Body.bodiesIn_disc.mpr ⟨h, Body.bodiesIn_nil⟩

theorem bodiesIn_compParts {D B : ℕ} {na nm : NodeParts P}
    (hs : ∀ Δ, (compParts Cat ws na nm).disc = some Δ → Disc.SmallSelf D B Δ)
    (hm : ∀ b, nm.body = some b → Body.BodiesIn D B b) :
    (∀ Δ, (compParts Cat ws na nm).disc = some Δ → Disc.BodiesIn D B Δ) ∧
      (∀ b, (compParts Cat ws na nm).body = some b → Body.BodiesIn D B b) := by
  unfold compParts at hs ⊢
  split
  · rename_i l b hl hb
    split_ifs with h1
    · simp only [hl, hb, discParts, if_pos h1] at hs
      exact bodiesIn_of_disc rfl rfl (Disc.bodiesIn_local.mpr ⟨hs _ rfl, hm b hb⟩)
    · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩
  · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩

theorem bodiesIn_regroupParts {D B : ℕ} {na nb : NodeParts P} {T : Option (List Item)}
    (hs : ∀ Δ, (regroupParts Cat ws na nb T).disc = some Δ → Disc.SmallSelf D B Δ)
    (ha : ∀ Δ, na.disc = some Δ → Disc.BodiesIn D B Δ)
    (hb : ∀ b, nb.body = some b → Body.BodiesIn D B b) :
    (∀ Δ, (regroupParts Cat ws na nb T).disc = some Δ → Disc.BodiesIn D B Δ) ∧
      (∀ b, (regroupParts Cat ws na nb T).body = some b → Body.BodiesIn D B b) := by
  unfold regroupParts at hs ⊢
  rcases hd : na.disc with _ | Δ <;> rcases hp : nb.port with _ | t <;> rcases T with _ | T <;>
    simp only [hd, hp] at hs ⊢ <;> try exact bodiesIn_compParts Cat ws hs hb
  split_ifs at hs ⊢ with h0
  · exact bodiesIn_of_disc rfl rfl (ha Δ hd)
  · exact bodiesIn_compParts Cat ws hs hb

theorem bodiesIn_crossWraps {D B : ℕ} (s : Bool) :
    ∀ (rs : List (ℕ × Bool)) (Δ : Disc Letter (Piece P)), Disc.BodiesIn D B Δ →
      Disc.BodiesIn D B (crossWraps Cat ws s rs Δ)
  | [], Δ, hΔ => hΔ
  | r :: rs, Δ, hΔ => Disc.bodiesIn_wrap.mpr (bodiesIn_crossWraps s rs Δ hΔ)

theorem bodiesIn_detRead {D B : ℕ} (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ) (s : Bool) (k : ℕ)
    (hr : (Cat.wl (Cat.readoutWire s k)).length + 3 ≤ D ∧ (Cat.wl (Cat.readoutWire s k)).length + 3 ≤ B) :
    ∀ (d p j : ℕ) (G : List ℕ) (Δ : Disc Letter (Piece P)), detRead Cat ws leg i s k d p j G = some Δ →
      Disc.BodiesIn D B Δ
  | 0, p, j, G, Δ, hΔ => by
      simp only [detRead, Option.map_eq_some_iff] at hΔ
      obtain ⟨e, -, rfl⟩ := hΔ
      refine Disc.bodiesIn_local.mpr ⟨⟨?_, ?_⟩, Body.bodiesIn_leg.mpr Body.bodiesIn_nil⟩
      · simp [Body.discs, Body.cutRoom, legRoom, Body.headLeg]; split_ifs <;> omega
      · simp [Body.legStrings, Body.cutRoom, legRoom, Body.headLeg]; split_ifs <;> omega
  | d + 1, p, j, G, Δ, hΔ => by
      simp only [detRead, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
      obtain ⟨xz, -, D', hD', rfl⟩ := hΔ
      exact bodiesIn_crossWraps Cat ws s _ _ (bodiesIn_detRead leg i s k hr d xz.2 j _ D' hD')

mutual
/-- **The constructions of the discs of a detached tree are bounded**: an equality tensor joins two discs, and a
readout has one string of legs, the colour, the loop and the string of its wire. -/
theorem bodiesIn_detTree {D B : ℕ} (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ) (s : Bool)
    (h2 : 2 ≤ D) (hr : ∀ k, (Cat.wl (Cat.readoutWire s k)).length + 3 ≤ D ∧ (Cat.wl (Cat.readoutWire s k)).length + 3 ≤ B) :
    ∀ (t : RTree) (j : ℕ) (G : List ℕ) (Δ : Disc Letter (Piece P)) (j' : ℕ),
      detTree Cat ws leg i s t j G = some (Δ, j') → Disc.BodiesIn D B Δ
  | .equality cs, j, G, Δ, j', hΔ => by
      simp only [detTree] at hΔ
      exact bodiesIn_detForest leg i s h2 hr cs j G Δ j' hΔ
  | .crossing _ p inv c, j, G, Δ, j', hΔ => by
      simp only [detTree, Option.map_eq_some_iff] at hΔ
      obtain ⟨dc, hdc, hdd⟩ := hΔ
      obtain ⟨rfl, -⟩ := Prod.mk.inj hdd
      exact bodiesIn_crossWraps Cat ws s _ _ (bodiesIn_detTree leg i s h2 hr c j _ dc.1 dc.2 hdc)
  | .readout _ k p d, j, G, Δ, j', hΔ => by
      simp only [detTree, Option.map_eq_some_iff, Prod.mk.injEq] at hΔ
      obtain ⟨D', hD', rfl, -⟩ := hΔ
      exact bodiesIn_detRead Cat ws leg i s k (hr k) d p j G D' hD'
  | .corner _, j, G, Δ, j', hΔ => by simp [detTree] at hΔ

theorem bodiesIn_detForest {D B : ℕ} (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ) (s : Bool)
    (h2 : 2 ≤ D) (hr : ∀ k, (Cat.wl (Cat.readoutWire s k)).length + 3 ≤ D ∧ (Cat.wl (Cat.readoutWire s k)).length + 3 ≤ B) :
    ∀ (cs : RForest) (j : ℕ) (G : List ℕ) (Δ : Disc Letter (Piece P)) (j' : ℕ),
      detForest Cat ws leg i s cs j G = some (Δ, j') → Disc.BodiesIn D B Δ
  | .nil, j, G, Δ, j', hΔ => by simp [detForest] at hΔ
  | .cons t .nil, j, G, Δ, j', hΔ => by
      simp only [detForest] at hΔ
      exact bodiesIn_detTree leg i s h2 hr t j G Δ j' hΔ
  | .cons t (.cons t' rest), j, G, Δ, j', hΔ => by
      simp only [detForest, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
      obtain ⟨dup, -, tj, htj, rj, hrj, hDD⟩ := hΔ
      obtain ⟨rfl, -⟩ := Prod.mk.inj hDD
      refine Disc.bodiesIn_local.mpr ⟨⟨?_, ?_⟩, Body.bodiesIn_disc.mpr ⟨bodiesIn_detForest leg i s h2 hr (.cons t' rest)
        tj.2 G rj.1 rj.2 hrj, Body.bodiesIn_disc.mpr ⟨bodiesIn_detTree leg i s h2 hr t (j + 1) _ tj.1 tj.2 htj,
          Body.bodiesIn_nil⟩⟩⟩
      · simp [eqDisc, Body.discs, Body.cutRoom]; omega
      · simp [eqDisc, Body.legStrings, Body.cutRoom]
end

theorem bodiesIn_detached {D B : ℕ} (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ) {m : Letter}
    {t : RTree} {G : List ℕ} {Δ : Disc Letter (Piece P)} (hΔ : detachedDisc Cat ws leg i m t G = some Δ) (h2 : 2 ≤ D)
    (hr : ∀ k, (Cat.wl (Cat.readoutWire (Cat.side m) k)).length + 3 ≤ D ∧
      (Cat.wl (Cat.readoutWire (Cat.side m) k)).length + 3 ≤ B)
    (hs : Disc.SmallSelf D B Δ) : Disc.BodiesIn D B Δ := by
  have h' := hΔ
  simp only [detachedDisc, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h'
  obtain ⟨incl, -, one, -, dt, hdt, two, -, rfl⟩ := h'
  exact Disc.bodiesIn_local.mpr ⟨hs, Body.bodiesIn_disc.mpr ⟨bodiesIn_detTree Cat ws leg i _ h2 hr t 2 G dt.1 dt.2 hdt,
    Body.bodiesIn_nil⟩⟩

/-! ## The constructions of the disc of the map of a rotated form -/

theorem bodiesIn_layer {D B : ℕ} (hD : 1 ≤ D) {p : Word} {t : Term Letter (Piece P)} {Δ : Disc Letter (Piece P)}
    (h : Disc.BodiesIn D B Δ) : Disc.BodiesIn D B (.local p (some t) (.disc Δ .nil)) :=
  Disc.bodiesIn_local.mpr ⟨⟨by simp [Body.discs, Body.cutRoom]; omega, by simp [Body.legStrings, Body.cutRoom]⟩,
    Body.bodiesIn_disc.mpr ⟨h, Body.bodiesIn_nil⟩⟩

theorem bodiesIn_rotWraps {D B : ℕ} (oR oL : Option (RotSide P)) (Δ : Disc Letter (Piece P))
    (h : Disc.BodiesIn D B Δ) : ∀ L, Disc.BodiesIn D B (rotWraps Cat ws oR oL L Δ)
  | [] => h
  | q :: L => by
      have ih := bodiesIn_rotWraps oR oL Δ h L
      simp only [rotWraps, List.foldr_cons] at ih ⊢
      exact Disc.bodiesIn_wrap.mpr ih

/-- **The constructions of the disc of a rotated form are bounded**: those of the family of the disc of the map, and
the inclusions and their adjoints, each with one disc and no legs. -/
theorem bodiesIn_rotDisc {D B : ℕ} (hD : 1 ≤ D) (oR oL : Option (RotSide P)) (c₁ c₂ : List Item)
    (dJ : Disc Letter (Piece P)) (hJ : Disc.BodiesIn D B dJ) : Disc.BodiesIn D B (rotDisc Cat ws oR oL c₁ c₂ dJ) := by
  unfold rotDisc
  refine Disc.bodiesIn_pairing.mpr ?_
  have hR : Disc.BodiesIn D B (adjR Cat oR oL dJ) := by
    cases oR with
    | none => exact hJ
    | some sp => exact bodiesIn_layer hD hJ
  have hL : Disc.BodiesIn D B (adjL Cat oR oL (adjR Cat oR oL dJ)) := by
    cases oL with
    | none => exact hR
    | some sp => exact bodiesIn_layer hD hR
  have hW := bodiesIn_rotWraps Cat ws oR oL _ hL (rotPorts Cat ws c₁)
  have hIL : Disc.BodiesIn D B (inclL Cat oR oL (rotWraps Cat ws oR oL (rotPorts Cat ws c₁)
      (adjL Cat oR oL (adjR Cat oR oL dJ)))) := by
    cases oL with
    | none => exact hW
    | some sp => exact bodiesIn_layer hD hW
  cases oR with
  | none => exact hIL
  | some sp => exact bodiesIn_layer hD hIL

/-- **The constructions (C1) of the family of the disc of a rotated form are bounded**, where those of the family of
the disc of the map are. -/
theorem rotMap_bodiesIn {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {K : RecordKit}
    {legs : ℕ → Option (List Item × List Item)} {dJ : Option (Disc Letter (Piece P))} {i tR tL j k : ℕ}
    {Δ : Disc Letter (Piece P)} {D B : ℕ} (hD : 1 ≤ D) (hΔ : rotMapDisc Cat ws leg K legs dJ i tR tL j k = some Δ)
    (hJ : ∀ Δ', dJ = some Δ' → Disc.BodiesIn D B Δ') : Disc.BodiesIn D B Δ := by
  obtain ⟨dJ', lR, lL, lJ, cJ, cR, cL, cLt, cRt, oR, oL, rfl, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ :=
    rotMapDisc_eq_some Cat ws leg hΔ
  exact bodiesIn_rotDisc Cat ws hD oR oL cJ.1 cJ.2 dJ' (hJ dJ' rfl)

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit) (r : Record)

/-- **The constructions (C1) of the discs of the nodes are bounded**: at most `d` discs, `ℓ` letters of legs and `k`
strings of legs. -/
def Record.BodiesBounded (d ℓ k : ℕ) : Prop :=
  ∀ j Δ, (Record.partsAt Cat leg K r j).disc = some Δ → ∀ p lam b, Δ = .local p lam b →
    b.discs ≤ d ∧ b.legLetters ≤ ℓ ∧ b.legStrings ≤ k

variable {Cat leg K r}

/-- **The constructions (C1) of the family are bounded** (Lemma 14.43, 'A port is bounded', case (a) boundedly
often): when the constructions of the discs of the nodes have at most `d ≥ 2` discs, `ℓ` letters of legs and `k`
strings of legs, and the strings of the wires of the listed readouts have at most `ℓ - 3` letters, every construction
(C1) of the family of the disc of a node, and of the discs that a node puts into a construction, has at most `d + ℓ`
discs and `k + ℓ` strings of legs. -/
theorem Record.familyBodies_bounded {d ℓ k : ℕ} (hD : 2 ≤ d) (hB : Record.BodiesBounded Cat leg K r d ℓ k)
    (hR : ∀ s j, (Cat.wl (Cat.readoutWire s j)).length + 3 ≤ ℓ) :
    ∀ i, i < r.exprs.length →
    (∀ Δ, (Record.partsAt Cat leg K r i).disc = some Δ → Disc.BodiesIn (d + ℓ) (k + ℓ) Δ) ∧
    (∀ b, (Record.partsAt Cat leg K r i).body = some b → Body.BodiesIn (d + ℓ) (k + ℓ) b) := by
  have hD : 2 ≤ d + ℓ := by omega
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi
  have hs : ∀ Δ, (Record.partsAt Cat leg K r i).disc = some Δ → Disc.SmallSelf (d + ℓ) (k + ℓ) Δ := by
    intro Δ h
    cases Δ with
    | «local» p lam b =>
        obtain ⟨h1, h2, h3⟩ := hB i _ h p lam b rfl
        have := Body.cutRoom_le_legLetters b
        exact ⟨by omega, by omega⟩
    | _ => trivial
  have IH : ∀ a, a < i → (∀ Δ, (Record.partsAt Cat leg K r a).disc = some Δ →
      Disc.BodiesIn (d + ℓ) (k + ℓ) Δ) ∧
      (∀ b, (Record.partsAt Cat leg K r a).body = some b → Body.BodiesIn (d + ℓ) (k + ℓ) b) :=
    fun a ha => ih a ha (by omega)
  have envDisc : ∀ a, ∀ Δ, (if a < i then Record.partsAt Cat leg K r a else ⟨none, none, none⟩).disc = some Δ →
      Disc.BodiesIn (d + ℓ) (k + ℓ) Δ := by
    intro a Δ e
    by_cases ha : a < i
    · rw [if_pos ha] at e; exact (IH a ha).1 Δ e
    · rw [if_neg ha] at e; cases e
  have envBody : ∀ a, ∀ b, (if a < i then Record.partsAt Cat leg K r a else ⟨none, none, none⟩).body = some b →
      Body.BodiesIn (d + ℓ) (k + ℓ) b := by
    intro a b e
    by_cases ha : a < i
    · rw [if_pos ha] at e; exact (IH a ha).2 b e
    · rw [if_neg ha] at e; cases e
  rw [partsAt_eq Cat leg K r i hi] at hs ⊢
  generalize r.exprs[i] = e at hs
  cases e with
  | fixed t s g =>
      simp only [nodeParts] at hs ⊢
      split
      · next x hx =>
        simp only [hx, localParts] at hs
        have hq := hs _ rfl
        exact bodiesIn_of_disc rfl rfl (Disc.bodiesIn_local.mpr ⟨hq, Body.bodiesIn_leg.mpr Body.bodiesIn_nil⟩)
      · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩
  | fixedMap t s g =>
      simp only [nodeParts] at hs ⊢
      split
      · next x hx =>
        simp only [hx, localParts] at hs
        have hq := hs _ rfl
        exact bodiesIn_of_disc rfl rfl (Disc.bodiesIn_local.mpr ⟨hq, Body.bodiesIn_leg.mpr Body.bodiesIn_nil⟩)
      · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩
  | cup p =>
      simp only [nodeParts]
      exact ⟨(fun Δ e => by cases e; exact Disc.bodiesIn_bend),
        (fun b e => by cases e; exact Body.bodiesIn_disc.mpr ⟨Disc.bodiesIn_bend, Body.bodiesIn_nil⟩)⟩
  | ident p =>
      simp only [nodeParts]
      exact ⟨(fun _ e => by cases e), (fun b e => by cases e; exact Body.bodiesIn_leg.mpr Body.bodiesIn_nil)⟩
  | scalar c0 a =>
      simp only [nodeParts] at hs ⊢
      by_cases ha : a < i
      · simp only [if_pos ha]; exact IH a ha
      · simp only [if_neg ha]; exact ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩
  | juxt a b =>
      refine ⟨fun Δ e => ?_, fun bb e => ?_⟩
      · have hq := hs Δ e
        simp only [nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
        obtain ⟨da, hda, db, hdb, rfl⟩ := e
        by_cases ha : a < i
        · by_cases hb : b < i
          · rw [if_pos ha] at hda; rw [if_pos hb] at hdb
            exact Disc.bodiesIn_local.mpr ⟨hq, Body.bodiesIn_disc.mpr ⟨(IH a ha).1 da hda,
              Body.bodiesIn_disc.mpr ⟨(IH b hb).1 db hdb, Body.bodiesIn_nil⟩⟩⟩
          · rw [if_neg hb] at hdb; cases hdb
        · rw [if_neg ha] at hda; cases hda
      · simp only [nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
        obtain ⟨ba, hba, bb', hbb, rfl⟩ := e
        by_cases ha : a < i
        · by_cases hb : b < i
          · rw [if_pos ha] at hba; rw [if_pos hb] at hbb
            exact (Body.bodiesIn_append ba bb').mpr ⟨(IH a ha).2 ba hba, (IH b hb).2 bb' hbb⟩
          · rw [if_neg hb] at hbb; cases hbb
        · rw [if_neg ha] at hba; cases hba
  | mtensor a b =>
      refine ⟨fun Δ e => ?_, fun bb e => ?_⟩
      · have hq := hs Δ e
        simp only [nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
        obtain ⟨da, hda, db, hdb, rfl⟩ := e
        by_cases ha : a < i
        · by_cases hb : b < i
          · rw [if_pos ha] at hda; rw [if_pos hb] at hdb
            exact Disc.bodiesIn_local.mpr ⟨hq, Body.bodiesIn_disc.mpr ⟨(IH a ha).1 da hda,
              Body.bodiesIn_disc.mpr ⟨(IH b hb).1 db hdb, Body.bodiesIn_nil⟩⟩⟩
          · rw [if_neg hb] at hdb; cases hdb
        · rw [if_neg ha] at hda; cases hda
      · simp only [nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
        obtain ⟨ba, hba, bb', hbb, rfl⟩ := e
        by_cases ha : a < i
        · by_cases hb : b < i
          · rw [if_pos ha] at hba; rw [if_pos hb] at hbb
            exact (Body.bodiesIn_append ba bb').mpr ⟨(IH a ha).2 ba hba, (IH b hb).2 bb' hbb⟩
          · rw [if_neg hb] at hbb; cases hbb
        · rw [if_neg ha] at hba; cases hba
  | placeCup p a n =>
      simp only [nodeParts] at hs ⊢
      split
      · rename_i c hc
        simp only [hc] at hs
        by_cases ha : a < i
        · simp only [if_pos ha] at hs ⊢
          have hD : ∀ Δ, ((Record.partsAt Cat leg K r a).disc.map fun da =>
              da.insertCups (plusKinds Cat r.program) (discLetters Cat r.program c.1).length
                (cupBlocks Cat r.program p (Record.gapPlan Cat K r))) = some Δ →
                Disc.BodiesIn (d + ℓ) (k + ℓ) Δ := by
            intro Δ e
            simp only [Option.map_eq_some_iff] at e
            obtain ⟨da, hda, rfl⟩ := e
            exact Disc.bodiesIn_insertCups _ _ _ hD da _ _ ((IH a ha).1 da hda)
          refine ⟨hD, fun b e => ?_⟩
          simp only [Option.map_eq_some_iff] at e
          obtain ⟨da, hda, rfl⟩ := e
          exact Body.bodiesIn_disc.mpr ⟨hD _ (by rw [hda]; rfl), Body.bodiesIn_nil⟩
        · simp only [if_neg ha]; exact ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩
      · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩
  | rotate a k =>
      simp only [nodeParts] at hs ⊢
      split
      · rename_i da c hda hc
        simp only [hda, hc, discParts] at hs
        have hq := hs _ rfl
        by_cases ha : a < i
        · rw [if_pos ha] at hda
          exact bodiesIn_of_disc rfl rfl (Disc.bodiesIn_pairing.mpr (bodiesIn_wrapItems Cat r.program da c.1 ((IH a ha).1 da hda)))
        · rw [if_neg ha] at hda; cases hda
      · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩
  | close a n p =>
      simp only [nodeParts] at hs ⊢
      split
      · rename_i da c hda hc
        simp only [hda, hc, discParts] at hs
        by_cases ha : a < i
        · rw [if_pos ha] at hda
          exact bodiesIn_of_disc rfl rfl (Disc.bodiesIn_pairing.mpr ((IH a ha).1 da hda))
        · rw [if_neg ha] at hda; cases hda
      · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩
  | bend a k =>
      simp only [nodeParts] at hs ⊢
      split
      · rename_i da c hda hc
        simp only [hda, hc, discParts] at hs
        have hq := hs _ rfl
        by_cases ha : a < i
        · rw [if_pos ha] at hda
          exact bodiesIn_of_disc rfl rfl (Disc.bodiesIn_local.mpr ⟨hq, Body.bodiesIn_leg.mpr
            (Body.bodiesIn_disc.mpr ⟨(IH a ha).1 da hda, Body.bodiesIn_nil⟩)⟩)
        · rw [if_neg ha] at hda; cases hda
      · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩
  | apply mm a =>
      simp only [nodeParts] at hs ⊢
      exact bodiesIn_compParts Cat r.program hs (envBody mm)
  | mcomp a mm =>
      simp only [nodeParts] at hs ⊢
      exact bodiesIn_regroupParts Cat r.program hs (envDisc a) (envBody mm)
  | transport _ _ _ => simp only [nodeParts]; exact ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩
  | detached t w =>
      simp only [nodeParts] at hs ⊢
      split
      · next m hm =>
        split
        · next Δ hΔ =>
          simp only [hm, hΔ, discParts] at hs
          exact bodiesIn_of_disc rfl rfl (bodiesIn_detached Cat r.program leg i hΔ hD
            (fun j => ⟨by have := hR (Cat.side m) j; omega, by have := hR (Cat.side m) j; omega⟩) (hs _ rfl))
        · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩
      · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩
  | rotMap tR tL j k =>
      simp only [nodeParts] at hs ⊢
      split
      · next Δ hΔ =>
        exact bodiesIn_of_disc rfl rfl (rotMap_bodiesIn Cat r.program (by omega) hΔ (envDisc j))
      · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩



end SymPlGH.Paper.Section14Composite
