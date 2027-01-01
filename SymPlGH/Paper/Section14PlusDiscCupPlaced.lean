module

public import SymPlGH.Paper.Section14CompositeInsertBlocks
public import SymPlGH.Paper.Section14PlusDiscTextGeometry
public import SymPlGH.Paper.Section14PlusDiscLetterMove
public import SymPlGH.Paper.Section14PlusDiscFamilyInsSeq

/-!
# A cup placed in a front, in the discs of the family (Section 14.10, Lemma 14.43, 'A cup in a front')

A cup `[] → X X^∨` placed at a position of the front of a disc (`Disc.insertCup`) is a bend of the family. Its letters
reach the front of the disc on the way out of the family: through the juxtapositions and the last factors of the
composites of the constructions (C1), (C2) and the bent wires, past the identities on the two sides of a pairing, and,
once a further cup is placed between its two legs, through the identities around the wrap that the bend becomes.
`PlacedCup K D X Q g` records this shape: the cup of `X` stands at the path `Q` of the term of `D`, and the letter number
`u < 2 |X|` of its target at the place `g u` of the front of `D`.

* `PlacedCup.insertCup_new`: the cup just placed at the position `n` stands at `Disc.insNew` with the places `n + u`;
* `PlacedCup.insertCup`: a cup placed later moves the path by `Disc.insT` and the places by `insShift`;
* `PlacedCup.insertCups_blocks`: the cups of the blocks of a string placed at `n` (`Disc.insertCups`), the letter `t`
  of the block `j` at `n + s_j + t` and its mirror image at `n + 2 |X| - 1 - (s_j + t)`, `s_j` the letters before it.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

variable {W A : Type} (K : Kinds W A)

mutual
/-- **A cup placed in a front, in a disc of the family**: the cup of `X` stands at the path `Q` of the term of the disc,
and the letter number `u < 2 |X|` of its target at the place `g u` of the front. -/
inductive PlacedCup : Disc W A → List W → List Step → (ℕ → ℕ) → Prop
  /-- The bend of the cup. -/
  | bend {X : List W} {g : ℕ → ℕ} : (∀ u < 2 * X.length, g u = u) → PlacedCup (.bend X) X [] g
  /-- The wrap that the bend becomes once cups are placed between its legs, its interior made of cups. -/
  | wrapCup {X : List W} {G : Disc W A} {g : ℕ → ℕ} : (∀ a ∈ (G.term K).parts, ∃ Y, a = K.cup Y) →
      (∀ u < 2 * X.length, g u = if u < X.length then u else u + (Disc.front K G).length) →
      PlacedCup (.wrap [] X (.ident X) G) X [Step.compL, Step.tens_r] g
  /-- Inside the disc wrapped by a construction (C2). -/
  | wrap {d : Disc W A} {X : List W} {Q : List Step} {f g : ℕ → ℕ} (p Y : List W) (chi : Term W A) :
      PlacedCup d X Q f → (∀ u < 2 * X.length, g u = Y.length + f u) →
      PlacedCup (.wrap p Y chi d) X ([Step.compR, Step.compR, Step.tens_r, Step.tens_l] ++ Q) g
  /-- Inside the disc of a pairing, on one of its two sides. -/
  | pairing {d : Disc W A} {X : List W} {Q : List Step} {f g : ℕ → ℕ} (L Y R : List W) (pp : A) :
      PlacedCup d X Q f → (∀ u < 2 * X.length, f u < L.length ∨ L.length + 2 * Y.length ≤ f u) →
      (∀ u < 2 * X.length, g u = if f u < L.length then f u else f u - 2 * Y.length) →
      PlacedCup (.pairing d L Y R pp) X (Step.compL :: Q) g
  /-- Inside the disc of wires bent into the front. -/
  | bendFront {d : Disc W A} {X : List W} {Q : List Step} {f g : ℕ → ℕ} (q Y : List W) :
      PlacedCup d X Q f → (∀ u < 2 * X.length, g u = f u) →
      PlacedCup (.bendFront q d Y) X ([Step.compR, Step.tens_l] ++ Q) g
  /-- Inside a disc of a construction (C1). -/
  | loc {b : Body W A} {X : List W} {Q : List Step} {g : ℕ → ℕ} (p : List W) (lam : Option (Term W A)) :
      PlacedCupB b X Q g → PlacedCup (.local p lam b) X ((if lam.isSome then [Step.compR] else []) ++ Q) g

/-- **A cup placed in a front, in a disc of a construction (C1)**, the path in the juxtaposition. -/
inductive PlacedCupB : Body W A → List W → List Step → (ℕ → ℕ) → Prop
  | here {d : Disc W A} {X : List W} {Q : List Step} {g : ℕ → ℕ} (r : Body W A) :
      PlacedCup d X Q g → PlacedCupB (.disc d r) X (Step.tens_l :: Q) g
  | disc {r : Body W A} {X : List W} {Q : List Step} {f g : ℕ → ℕ} (d : Disc W A) :
      PlacedCupB r X Q f → (∀ u < 2 * X.length, g u = (Disc.front K d).length + f u) →
      PlacedCupB (.disc d r) X (Step.tens_r :: Q) g
  | leg {r : Body W A} {X : List W} {Q : List Step} {f g : ℕ → ℕ} (w : List W) :
      PlacedCupB r X Q f → (∀ u < 2 * X.length, g u = w.length + f u) →
      PlacedCupB (.leg w r) X (Step.tens_r :: Q) g
end

variable {K}

theorem PlacedCup.loc_none {b : Body W A} {X : List W} {Q : List Step} {g : ℕ → ℕ} (p : List W)
    (h : PlacedCupB K b X Q g) : PlacedCup K (.local p none b) X Q g := by
  simpa using PlacedCup.loc p none h

theorem PlacedCup.loc_some {b : Body W A} {X : List W} {Q : List Step} {g : ℕ → ℕ} (p : List W) (l : Term W A)
    (h : PlacedCupB K b X Q g) : PlacedCup K (.local p (some l) b) X (Step.compR :: Q) g := by
  simpa using PlacedCup.loc p (some l) h

mutual
/-- The places of the letters depend only on the map below `2 |X|`. -/
theorem PlacedCup.congr : ∀ {D : Disc W A} {X : List W} {Q : List Step} {g g' : ℕ → ℕ},
    PlacedCup K D X Q g → (∀ u < 2 * X.length, g' u = g u) → PlacedCup K D X Q g'
  | _, _, _, _, _, .bend hg, he => .bend fun u hu => (he u hu).trans (hg u hu)
  | _, _, _, _, _, .wrapCup hG hg, he => .wrapCup hG fun u hu => (he u hu).trans (hg u hu)
  | _, _, _, _, _, .wrap p Y chi h hg, he => .wrap p Y chi h fun u hu => (he u hu).trans (hg u hu)
  | _, _, _, _, _, .pairing L Y R pp h hs hg, he => .pairing L Y R pp h hs fun u hu => (he u hu).trans (hg u hu)
  | _, _, _, _, _, .bendFront q Y h hg, he => .bendFront q Y h fun u hu => (he u hu).trans (hg u hu)
  | _, _, _, _, _, .loc p lam h, he => .loc p lam (PlacedCupB.congr h he)

theorem PlacedCupB.congr : ∀ {b : Body W A} {X : List W} {Q : List Step} {g g' : ℕ → ℕ},
    PlacedCupB K b X Q g → (∀ u < 2 * X.length, g' u = g u) → PlacedCupB K b X Q g'
  | _, _, _, _, _, .here r h, he => .here r (PlacedCup.congr h he)
  | _, _, _, _, _, .disc d h hg, he => .disc d h fun u hu => (he u hu).trans (hg u hu)
  | _, _, _, _, _, .leg w h hg, he => .leg w h fun u hu => (he u hu).trans (hg u hu)
end

mutual
/-- **The letters of the cup stand in the front.** -/
theorem PlacedCup.lt : ∀ {D : Disc W A} {X : List W} {Q : List Step} {g : ℕ → ℕ},
    PlacedCup K D X Q g → D.Valid K → ∀ u < 2 * X.length, g u < (Disc.front K D).length
  | _, _, _, _, .bend hg, _, u, hu => by
      rw [hg u hu]; simp [Disc.front, len_dualStr]; omega
  | _, _, _, _, .wrapCup _ hg, _, u, hu => by
      rw [hg u hu]; simp only [Disc.front, List.length_append, len_dualStr]
      split_ifs <;> omega
  | _, _, _, _, .wrap p Y chi h hg, hv, u, hu => by
      have := PlacedCup.lt h hv.1 u hu
      rw [hg u hu]; simp only [Disc.front, List.length_append, len_dualStr]; omega
  | _, _, _, _, .pairing L Y R pp h hs hg, hv, u, hu => by
      have h1 := PlacedCup.lt h hv.1 u hu
      rw [hv.2.1] at h1
      simp only [List.length_append, len_dualStr] at h1
      rw [hg u hu]; simp only [Disc.front, List.length_append]
      have := hs u hu
      split_ifs <;> omega
  | _, _, _, _, .bendFront q Y h hg, hv, u, hu => by
      have := PlacedCup.lt h hv.1 u hu
      rw [hg u hu]; simp only [Disc.front, List.length_append, len_dualStr]; omega
  | _, _, _, _, .loc p none h, hv, u, hu => PlacedCupB.lt h hv.1 u hu
  | _, _, _, _, .loc p (some l) h, hv, u, hu => PlacedCupB.lt h hv.1 u hu

theorem PlacedCupB.lt : ∀ {b : Body W A} {X : List W} {Q : List Step} {g : ℕ → ℕ},
    PlacedCupB K b X Q g → b.Valid K → ∀ u < 2 * X.length, g u < (Body.front K b).length
  | _, _, _, _, .here r h, hv, u, hu => by
      have := PlacedCup.lt h hv.1 u hu
      simp only [Body.front, List.length_append]; omega
  | _, _, _, _, .disc d h hg, hv, u, hu => by
      have := PlacedCupB.lt h hv.2 u hu
      rw [hg u hu]; simp only [Body.front, List.length_append]; omega
  | _, _, _, _, .leg w h hg, hv, u, hu => by
      have := PlacedCupB.lt h hv u hu
      rw [hg u hu]; simp only [Body.front, List.length_append]; omega
end

variable {D : Disc W A} {X : List W} {Q : List Step} {g : ℕ → ℕ}

/-- A cup placed at the start of the front: the disc stands after the new bend. -/
theorem PlacedCup.start (h : PlacedCup K D X Q g) (p Z : List W) :
    PlacedCup K (.local p none (.disc (.bend Z) (.disc D .nil))) X ([Step.tens_r, Step.tens_l] ++ Q)
      (insShift 0 (2 * Z.length) ∘ g) :=
  PlacedCup.loc_none p (.disc _ (.here _ h) fun u _ => by
    simp [insShift, Disc.front, len_dualStr]; omega)

/-- A cup placed at the end of the front: the disc stands before the new bend. -/
theorem PlacedCup.finish (h : PlacedCup K D X Q g) (hv : D.Valid K) (p Z : List W) {m : ℕ}
    (hm : (Disc.front K D).length ≤ m) :
    PlacedCup K (.local p none (.disc D (.disc (.bend Z) .nil))) X ([Step.tens_l] ++ Q)
      (insShift m (2 * Z.length) ∘ g) := by
  refine PlacedCup.loc_none p (.here _ (h.congr fun u hu => ?_))
  have := h.lt hv u hu
  simp only [Function.comp_apply, insShift]
  split_ifs <;> omega

theorem insShift_add_left (a m k j : ℕ) (ha : a ≤ m) : insShift m k (a + j) = a + insShift (m - a) k j := by
  simp only [insShift]; split_ifs <;> omega

mutual
/-- **A cup placed later** moves the path of the cup by `Disc.insT` and its places by `insShift`. -/
theorem PlacedCup.insertCup : ∀ (D : Disc W A) {X : List W} {Q : List Step} {g : ℕ → ℕ} (m : ℕ) (Z : List W),
    PlacedCup K D X Q g → D.Valid K → D.Placeable K m → m ≤ (Disc.front K D).length →
    PlacedCup K (D.insertCup K m Z) X (D.insT K m Z Q) (insShift m (2 * Z.length) ∘ g)
  | .local p lam b, X, Q, g, m, Z, h, hv, hp, hm => by
      unfold Disc.insertCup Disc.insT
      split_ifs with h0 h1
      · subst h0; exact h.start p Z
      · exact h.finish hv p Z h1
      · have hb : Body.Placeable K b m := by
          rcases hp with h' | h' | h'
          · exact absurd h' h0
          · exact absurd h' h1
          · exact h'
        cases h with
        | loc _ _ hB =>
          cases lam with
          | none =>
            exact PlacedCup.loc_none p (PlacedCupB.insertCup b m Z (by simpa using hB) hv.1 hb hm)
          | some l =>
            exact PlacedCup.loc_some p l (PlacedCupB.insertCup b m Z (by simpa using hB) hv.1 hb hm)
  | .wrap p Y chi d, X, Q, g, m, Z, h, hv, hp, hm => by
      unfold Disc.insertCup Disc.insT
      split_ifs with h0 h1
      · subst h0; exact h.start p Z
      · exact h.finish hv p Z h1
      · obtain ⟨hY, hd, hpd⟩ : Y.length ≤ m ∧ m ≤ Y.length + (Disc.front K d).length ∧
            Disc.Placeable K d (m - Y.length) := by
          rcases hp with h' | h' | h'
          · exact absurd h' h0
          · exact absurd h' h1
          · exact h'
        cases h with
        | wrapCup hG hg =>
          refine PlacedCup.wrapCup (fun a ha => ?_) fun u hu => ?_
          · rcases (parts_insertCup_iff _ _ _ _ a).mp ha with ha | ha
            · exact hG a ha
            · exact ⟨Z, ha⟩
          · rw [len_front_insertCup _ _ Z hpd (by omega)]
            simp only [Function.comp_apply, hg u hu, insShift]
            split_ifs <;> omega
        | wrap _ _ _ h' hg =>
          refine PlacedCup.wrap p Y chi (PlacedCup.insertCup d (m - Y.length) Z h' hv.1 hpd (by omega))
            fun u hu => ?_
          simp only [Function.comp_apply, hg u hu]
          exact insShift_add_left _ _ _ _ hY
  | .bend Y, X, Q, g, m, Z, h, hv, hp, hm => by
      unfold Disc.insertCup Disc.insT
      split_ifs with h0 h1
      · subst h0; exact h.start [] Z
      · exact h.finish hv [] Z h1
      · have hn : m = Y.length := by
          rcases hp with h' | h' | h'
          · exact absurd h' h0
          · exact absurd h' h1
          · exact h'
        subst hn
        cases h with
        | bend hg =>
          refine PlacedCup.wrapCup (fun a ha => ⟨Z, ?_⟩) fun u hu => ?_
          · simpa [Disc.term, Term.parts] using ha
          · simp only [Function.comp_apply, hg u hu, insShift, Disc.front, List.length_append, len_dualStr]
            split_ifs <;> omega
  | .pairing d L Y R pp, X, Q, g, m, Z, h, hv, hp, hm => by
      unfold Disc.insertCup Disc.insT
      split_ifs with h0 h1 h2
      · subst h0; exact h.start _ Z
      · exact h.finish hv _ Z h1
      · cases h with
        | pairing _ _ _ _ h' hs hg =>
          have hpd : Disc.Placeable K d m := by
            rcases hp with h' | h' | h' | h'
            · exact absurd h' h0
            · exact absurd h' h1
            · exact h'.2
            · omega
          have hfr := hv.2.1
          have hmd : m ≤ (Disc.front K d).length := by
            rw [hfr]; simp only [List.length_append]; omega
          have hlen : (L.take m ++ (Z ++ dualStr K Z) ++ L.drop m).length = L.length + 2 * Z.length := by
            simp [len_dualStr]; omega
          refine PlacedCup.pairing _ Y R pp (PlacedCup.insertCup d m Z h' hv.1 hpd hmd) (fun u hu => ?_)
            fun u hu => ?_
          · have := hs u hu
            rw [hlen]; simp only [Function.comp_apply, insShift]; split_ifs <;> omega
          · have := hs u hu
            rw [hlen]; simp only [Function.comp_apply, hg u hu, insShift]; split_ifs <;> omega
      · cases h with
        | pairing _ _ _ _ h' hs hg =>
          have hpd : Disc.Placeable K d (m + 2 * Y.length) := by
            rcases hp with h' | h' | h' | h'
            · exact absurd h' h0
            · exact absurd h' h1
            · exact absurd h'.1 h2
            · exact h'.2
          have hfr := hv.2.1
          have hmd : m + 2 * Y.length ≤ (Disc.front K d).length := by
            rw [hfr]; simp only [Disc.front, List.length_append, len_dualStr] at hm ⊢; omega
          refine PlacedCup.pairing L Y _ pp (PlacedCup.insertCup d _ Z h' hv.1 hpd hmd) (fun u hu => ?_)
            fun u hu => ?_
          · have := hs u hu
            simp only [Function.comp_apply, insShift]; split_ifs <;> omega
          · have := hs u hu
            simp only [Function.comp_apply, hg u hu, insShift]; split_ifs <;> omega
  | .bendFront q d Y, X, Q, g, m, Z, h, hv, hp, hm => by
      unfold Disc.insertCup Disc.insT
      split_ifs with h0 h1
      · subst h0; exact h.start q Z
      · exact h.finish hv q Z h1
      · obtain ⟨hn, hpd⟩ : m ≤ (Disc.front K d).length ∧ Disc.Placeable K d m := by
          rcases hp with h' | h' | h'
          · exact absurd h' h0
          · exact absurd h' h1
          · exact h'
        cases h with
        | bendFront _ _ h' hg =>
          exact PlacedCup.bendFront q Y (PlacedCup.insertCup d m Z h' hv.1 hpd hn) fun u hu => by
            simp only [Function.comp_apply, hg u hu]

/-- A cup placed later in the front of a construction (C1). -/
theorem PlacedCupB.insertCup : ∀ (b : Body W A) {X : List W} {Q : List Step} {g : ℕ → ℕ} (m : ℕ) (Z : List W),
    PlacedCupB K b X Q g → b.Valid K → b.Placeable K m → m ≤ (Body.front K b).length →
    PlacedCupB K (b.insertCup K m Z) X (b.insT K m Z Q) (insShift m (2 * Z.length) ∘ g)
  | .nil, _, _, _, _, _, h, _, _, _ => nomatch h
  | .disc d r, X, Q, g, m, Z, h, hv, hp, hm => by
      unfold Body.insertCup Body.insT
      split_ifs with h1
      · have hpd : Disc.Placeable K d m := by
          rcases hp with h' | h'
          · exact h'.2
          · omega
        cases h with
        | here _ h' => exact .here r (PlacedCup.insertCup d m Z h' hv.1 hpd h1)
        | disc _ h' hg =>
          refine .disc _ h' fun u hu => ?_
          rw [len_front_insertCup d m Z hpd h1]
          simp only [Function.comp_apply, hg u hu, insShift]; split_ifs <;> omega
      · have hpr : Body.Placeable K r (m - (Disc.front K d).length) := by
          rcases hp with h' | h'
          · omega
          · exact h'.2
        cases h with
        | here _ h' =>
          refine .here _ (h'.congr fun u hu => ?_)
          have := h'.lt hv.1 u hu
          simp only [Function.comp_apply, insShift]; split_ifs <;> omega
        | disc _ h' hg =>
          have hm' : m - (Disc.front K d).length ≤ (Body.front K r).length := by
            simp only [Body.front, List.length_append] at hm; omega
          refine .disc d (PlacedCupB.insertCup r _ Z h' hv.2 hpr hm') fun u hu => ?_
          simp only [Function.comp_apply, hg u hu]
          exact insShift_add_left _ _ _ _ (by omega)
  | .leg w r, X, Q, g, m, Z, h, hv, hp, hm => by
      unfold Body.insertCup Body.insT
      split_ifs with h1
      · have hn : m ≤ w.length := by rcases h1 with h' | h' <;> omega
        cases h with
        | leg _ h' hg =>
          refine .leg _ (.disc _ (.leg _ h' fun u _ => rfl) fun u _ => rfl) fun u hu => ?_
          simp only [Function.comp_apply, hg u hu, insShift, Disc.front, List.length_append, len_dualStr,
            List.length_take, List.length_drop]
          split_ifs <;> omega
      · have hpr : Body.Placeable K r (m - w.length) := by
          rcases hp with h' | h' | h'
          · exact absurd (.inl h') h1
          · exact absurd (.inr h') h1
          · exact h'.2
        cases h with
        | leg _ h' hg =>
          have hm' : m - w.length ≤ (Body.front K r).length := by
            simp only [Body.front, List.length_append] at hm; omega
          refine .leg w (PlacedCupB.insertCup r _ Z h' hv hpr hm') fun u hu => ?_
          have hw : w.length ≤ m := by
            by_contra hc; exact h1 (.inl (by omega))
          simp only [Function.comp_apply, hg u hu]
          exact insShift_add_left _ _ _ _ hw
end

mutual
/-- **The cup just placed** at the position `n` of the front stands at the position of the new bend (`Disc.insNew`),
its letter number `u` at the place `n + u`. -/
theorem PlacedCup.insertCup_new : ∀ (D : Disc W A) (n : ℕ) (X : List W), D.Valid K → D.Placeable K n →
    n ≤ (Disc.front K D).length → PlacedCup K (D.insertCup K n X) X (D.insNew K n X) (fun u => n + u)
  | .local p lam b, n, X, hv, hp, hn => by
      unfold Disc.insertCup Disc.insNew
      split_ifs with h0 h1
      · subst h0; exact PlacedCup.loc_none p (.here _ (.bend fun u _ => by omega))
      · exact PlacedCup.loc_none p (.disc _ (.here _ (.bend fun u _ => rfl)) fun u _ => by omega)
      · have hb : Body.Placeable K b n := by
          rcases hp with h' | h' | h'
          · exact absurd h' h0
          · exact absurd h' h1
          · exact h'
        cases lam with
        | none => exact PlacedCup.loc_none p (PlacedCupB.insertCup_new b n X hv.1 hb hn)
        | some l => exact PlacedCup.loc_some p l (PlacedCupB.insertCup_new b n X hv.1 hb hn)
  | .wrap p Y chi d, n, X, hv, hp, hn => by
      unfold Disc.insertCup Disc.insNew
      split_ifs with h0 h1
      · subst h0; exact PlacedCup.loc_none p (.here _ (.bend fun u _ => by omega))
      · exact PlacedCup.loc_none p (.disc _ (.here _ (.bend fun u _ => rfl)) fun u _ => by omega)
      · obtain ⟨hY, hd, hpd⟩ : Y.length ≤ n ∧ n ≤ Y.length + (Disc.front K d).length ∧
            Disc.Placeable K d (n - Y.length) := by
          rcases hp with h' | h' | h'
          · exact absurd h' h0
          · exact absurd h' h1
          · exact h'
        exact PlacedCup.wrap p Y chi (PlacedCup.insertCup_new d (n - Y.length) X hv.1 hpd (by omega))
          fun u _ => by omega
  | .bend Y, n, X, hv, hp, hn => by
      unfold Disc.insertCup Disc.insNew
      split_ifs with h0 h1
      · subst h0; exact PlacedCup.loc_none [] (.here _ (.bend fun u _ => by omega))
      · exact PlacedCup.loc_none [] (.disc _ (.here _ (.bend fun u _ => rfl)) fun u _ => by omega)
      · have hn' : n = Y.length := by
          rcases hp with h' | h' | h'
          · exact absurd h' h0
          · exact absurd h' h1
          · exact h'
        subst hn'
        exact PlacedCup.wrap [] Y (.ident Y) (.bend fun u _ => rfl) fun u _ => rfl
  | .pairing d L Y R pp, n, X, hv, hp, hn => by
      unfold Disc.insertCup Disc.insNew
      split_ifs with h0 h1 h2
      · subst h0; exact PlacedCup.loc_none _ (.here _ (.bend fun u _ => by omega))
      · exact PlacedCup.loc_none _ (.disc _ (.here _ (.bend fun u _ => rfl)) fun u _ => by omega)
      · have hpd : Disc.Placeable K d n := by
          rcases hp with h' | h' | h' | h'
          · exact absurd h' h0
          · exact absurd h' h1
          · exact h'.2
          · omega
        have hmd : n ≤ (Disc.front K d).length := by
          rw [hv.2.1]; simp only [List.length_append]; omega
        have hlen : (L.take n ++ (X ++ dualStr K X) ++ L.drop n).length = L.length + 2 * X.length := by
          simp [len_dualStr]; omega
        refine PlacedCup.pairing _ Y R pp (PlacedCup.insertCup_new d n X hv.1 hpd hmd) (fun u hu => ?_)
          fun u hu => ?_
        · rw [hlen]; omega
        · rw [hlen]; split_ifs <;> omega
      · have hpd : Disc.Placeable K d (n + 2 * Y.length) := by
          rcases hp with h' | h' | h' | h'
          · exact absurd h' h0
          · exact absurd h' h1
          · exact absurd h'.1 h2
          · exact h'.2
        have hmd : n + 2 * Y.length ≤ (Disc.front K d).length := by
          rw [hv.2.1]; simp only [Disc.front, List.length_append, len_dualStr] at hn ⊢; omega
        refine PlacedCup.pairing L Y _ pp (PlacedCup.insertCup_new d _ X hv.1 hpd hmd) (fun u _ => ?_)
          fun u _ => ?_
        · omega
        · split_ifs <;> omega
  | .bendFront q d Y, n, X, hv, hp, hn => by
      unfold Disc.insertCup Disc.insNew
      split_ifs with h0 h1
      · subst h0; exact PlacedCup.loc_none q (.here _ (.bend fun u _ => by omega))
      · exact PlacedCup.loc_none q (.disc _ (.here _ (.bend fun u _ => rfl)) fun u _ => by omega)
      · obtain ⟨hn', hpd⟩ : n ≤ (Disc.front K d).length ∧ Disc.Placeable K d n := by
          rcases hp with h' | h' | h'
          · exact absurd h' h0
          · exact absurd h' h1
          · exact h'
        exact PlacedCup.bendFront q Y (PlacedCup.insertCup_new d n X hv.1 hpd hn') fun u _ => rfl

/-- The cup just placed in the front of a construction (C1). -/
theorem PlacedCupB.insertCup_new : ∀ (b : Body W A) (n : ℕ) (X : List W), b.Valid K → b.Placeable K n →
    n ≤ (Body.front K b).length → PlacedCupB K (b.insertCup K n X) X (b.insNew K n X) (fun u => n + u)
  | .nil, n, X, _, _, hn => by
      have : n = 0 := by simpa [Body.front] using hn
      subst this
      exact .here _ (.bend fun u _ => by omega)
  | .disc d r, n, X, hv, hp, hn => by
      unfold Body.insertCup Body.insNew
      split_ifs with h1
      · have hpd : Disc.Placeable K d n := by
          rcases hp with h' | h'
          · exact h'.2
          · omega
        exact .here r (PlacedCup.insertCup_new d n X hv.1 hpd h1)
      · have hpr : Body.Placeable K r (n - (Disc.front K d).length) := by
          rcases hp with h' | h'
          · omega
          · exact h'.2
        have hn' : n - (Disc.front K d).length ≤ (Body.front K r).length := by
          simp only [Body.front, List.length_append] at hn; omega
        exact .disc d (PlacedCupB.insertCup_new r _ X hv.2 hpr hn') fun u _ => by omega
  | .leg w r, n, X, hv, hp, hn => by
      unfold Body.insertCup Body.insNew
      split_ifs with h1
      · have hn' : n ≤ w.length := by rcases h1 with h' | h' <;> omega
        exact .leg _ (.here _ (.bend fun u _ => rfl)) fun u _ => by simp only [List.length_take]; omega
      · have hpr : Body.Placeable K r (n - w.length) := by
          rcases hp with h' | h' | h'
          · exact absurd (.inl h') h1
          · exact absurd (.inr h') h1
          · exact h'.2
        have hw : w.length ≤ n := by
          by_contra hc; exact h1 (.inl (by omega))
        have hn' : n - w.length ≤ (Body.front K r).length := by
          simp only [Body.front, List.length_append] at hn; omega
        exact .leg w (PlacedCupB.insertCup_new r _ X hv hpr hn') fun u _ => by omega
end

end SymPlGH.Paper.Section14Composite
