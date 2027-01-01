module

public import SymPlGH.Paper.Section14PlusDiscLetterMove

/-!
# A cup placed in a disc of the family, seen from an outer disc (Section 14.10, Lemma 14.47)

A disc `F` of the family of a disc `G` at a path `P` (`FamDiscAt`) receives a cup placed at the position `n` of the
front of `G` when the cup goes down the path into `F` (`InsRoute G n P F m`, the cup at the position `m` of the front
of `F`). Then everything about the cup in `G` under `P` is the same as in `F`, under `P`: the moved paths, the split
identities, the cuts of fronts and the new bend (`InsRoute.insT`, `InsRoute.insId`, `InsRoute.insCut`,
`InsRoute.insNew`), and `F` with the cup placed is at `P` in `G` with the cup placed (`InsRoute.famDiscAt`). Otherwise
the cup misses `F`: `F` moves whole to the moved path of `P`, and nothing under it is cut or split (`InsMiss`,
`FamDiscAt.route_or_miss`).

For the entries: `insEnt` reads an entry through its full path (`insEnt_normE`); under a route it is the move in `F`
under the path (`insEnt_route`), and at a disc the cup misses an entry under it moves with the disc (`insEnt_miss`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

variable {W A : Type} (K : Kinds W A)

/-! ## The route of a cup -/

mutual
/-- **The cup placed at the position `n` of the front of `G` goes down the path `P` into the disc `F` of the family**,
at the position `m` of its front: at every construction on the way the position is not at an end of the front. -/
inductive InsRoute : Disc W A → ℕ → List Step → Disc W A → ℕ → Prop
  | here {d : Disc W A} {n : ℕ} : InsRoute d n [] d n
  | localN {p : List W} {b : Body W A} {n : ℕ} {P : List Step} {F : Disc W A} {m : ℕ} :
      n ≠ 0 → ¬ (Disc.front K (.local p none b)).length ≤ n → InsRouteB b n P F m →
      InsRoute (.local p none b) n P F m
  | localS {p : List W} {l : Term W A} {b : Body W A} {n : ℕ} {P : List Step} {F : Disc W A} {m : ℕ} :
      n ≠ 0 → ¬ (Disc.front K (.local p (some l) b)).length ≤ n → InsRouteB b n P F m →
      InsRoute (.local p (some l) b) n (Step.compR :: P) F m
  | wrap {p Y : List W} {chi : Term W A} {d : Disc W A} {n : ℕ} {P : List Step} {F : Disc W A} {m : ℕ} :
      n ≠ 0 → ¬ (Disc.front K (.wrap p Y chi d)).length ≤ n → InsRoute d (n - Y.length) P F m →
      InsRoute (.wrap p Y chi d) n (Step.compR :: Step.compR :: Step.tens_r :: Step.tens_l :: P) F m
  | pairingL {d : Disc W A} {L Y R : List W} {pp : A} {n : ℕ} {P : List Step} {F : Disc W A} {m : ℕ} :
      n ≠ 0 → ¬ (Disc.front K (.pairing d L Y R pp)).length ≤ n → n ≤ L.length → InsRoute d n P F m →
      InsRoute (.pairing d L Y R pp) n (Step.compL :: P) F m
  | pairingR {d : Disc W A} {L Y R : List W} {pp : A} {n : ℕ} {P : List Step} {F : Disc W A} {m : ℕ} :
      n ≠ 0 → ¬ (Disc.front K (.pairing d L Y R pp)).length ≤ n → ¬ n ≤ L.length →
      InsRoute d (n + 2 * Y.length) P F m → InsRoute (.pairing d L Y R pp) n (Step.compL :: P) F m
  | bendFront {q : List W} {d : Disc W A} {Y : List W} {n : ℕ} {P : List Step} {F : Disc W A} {m : ℕ} :
      n ≠ 0 → ¬ (Disc.front K (.bendFront q d Y)).length ≤ n → InsRoute d n P F m →
      InsRoute (.bendFront q d Y) n (Step.compR :: Step.tens_l :: P) F m

/-- The cup placed in the front of a construction (C1) goes down a path into a disc of its family. -/
inductive InsRouteB : Body W A → ℕ → List Step → Disc W A → ℕ → Prop
  | disc {d : Disc W A} {r : Body W A} {n : ℕ} {P : List Step} {F : Disc W A} {m : ℕ} :
      n ≤ (Disc.front K d).length → InsRoute d n P F m → InsRouteB (.disc d r) n (Step.tens_l :: P) F m
  | discR {d : Disc W A} {r : Body W A} {n : ℕ} {P : List Step} {F : Disc W A} {m : ℕ} :
      ¬ n ≤ (Disc.front K d).length → InsRouteB r (n - (Disc.front K d).length) P F m →
      InsRouteB (.disc d r) n (Step.tens_r :: P) F m
  | legR {w : List W} {r : Body W A} {n : ℕ} {P : List Step} {F : Disc W A} {m : ℕ} :
      ¬ (n < w.length ∨ (n = w.length ∧ r.headLeg)) → InsRouteB r (n - w.length) P F m →
      InsRouteB (.leg w r) n (Step.tens_r :: P) F m
end

variable {K}

theorem InsRouteB.ne_nil : ∀ {b : Body W A} {n : ℕ} {P : List Step} {F : Disc W A} {m : ℕ},
    InsRouteB K b n P F m → ∃ s P', P = s :: P'
  | _, _, _, _, _, .disc _ _ => ⟨_, _, rfl⟩
  | _, _, _, _, _, .discR _ _ => ⟨_, _, rfl⟩
  | _, _, _, _, _, .legR _ _ => ⟨_, _, rfl⟩

theorem preSplit_nil (s : List Step × List Step × ℕ) : preSplit [] s = s := by simp [preSplit]

theorem map_preSplit_map (a b : List Step) (o : Option (List Step × List Step × ℕ)) :
    (o.map (preSplit b)).map (preSplit a) = o.map (preSplit (a ++ b)) := by
  cases o <;> simp [preSplit]

mutual
/-- **The moved paths under a route** are those in the disc at its end, under the path. -/
theorem InsRoute.insT : ∀ {G : Disc W A} {n : ℕ} {P : List Step} {F : Disc W A} {m : ℕ}, InsRoute K G n P F m →
    ∀ (X : List W) (Q : List Step), Disc.insT K G n X (P ++ Q) = P ++ Disc.insT K F m X Q
  | _, _, _, _, _, .here, X, Q => rfl
  | _, _, _, _, _, .localN h0 h1 hb, X, Q => by
      simp only [Disc.insT, h0, h1, ite_false]; exact InsRouteB.insT hb X Q
  | _, _, _, _, _, .localS h0 h1 hb, X, Q => by
      simp only [Disc.insT, h0, h1, ite_false, List.cons_append]; rw [InsRouteB.insT hb X Q]
  | _, _, _, _, _, .wrap h0 h1 hd, X, Q => by
      simp only [Disc.insT, h0, h1, ite_false, List.cons_append, List.nil_append]; rw [InsRoute.insT hd X Q]
  | _, _, _, _, _, .pairingL h0 h1 h2 hd, X, Q => by
      simp only [Disc.insT, h0, h1, h2, ite_false, ite_true, List.cons_append]; rw [InsRoute.insT hd X Q]
  | _, _, _, _, _, .pairingR h0 h1 h2 hd, X, Q => by
      simp only [Disc.insT, h0, h1, h2, ite_false, List.cons_append]; rw [InsRoute.insT hd X Q]
  | _, _, _, _, _, .bendFront h0 h1 hd, X, Q => by
      simp only [Disc.insT, h0, h1, ite_false, List.cons_append]; rw [InsRoute.insT hd X Q]

theorem InsRouteB.insT : ∀ {b : Body W A} {n : ℕ} {P : List Step} {F : Disc W A} {m : ℕ}, InsRouteB K b n P F m →
    ∀ (X : List W) (Q : List Step), Body.insT K b n X (P ++ Q) = P ++ Disc.insT K F m X Q
  | _, _, _, _, _, .disc h0 hd, X, Q => by
      simp only [Body.insT, h0, ite_true, List.cons_append]; rw [InsRoute.insT hd X Q]
  | _, _, _, _, _, .discR h0 hr, X, Q => by
      simp only [Body.insT, h0, ite_false, List.cons_append]; rw [InsRouteB.insT hr X Q]
  | _, _, _, _, _, .legR h0 hr, X, Q => by
      simp only [Body.insT, h0, ite_false, List.cons_append]; rw [InsRouteB.insT hr X Q]
end

mutual
/-- **The split identities under a route** are those in the disc at its end, under the path. -/
theorem InsRoute.insId : ∀ {G : Disc W A} {n : ℕ} {P : List Step} {F : Disc W A} {m : ℕ}, InsRoute K G n P F m →
    ∀ (X : List W) (Q : List Step), Disc.insId K G n X (P ++ Q) = (Disc.insId K F m X Q).map (preSplit P)
  | _, _, _, _, _, .here, X, Q => by
      simp only [List.nil_append]; cases Disc.insId K _ _ X Q <;> simp [preSplit_nil]
  | _, _, _, _, _, .localN h0 h1 hb, X, Q => by
      simp only [Disc.insId, h0, h1, ite_false]; exact InsRouteB.insId hb X Q
  | _, _, _, _, _, .localS h0 h1 hb, X, Q => by
      simp only [Disc.insId, h0, h1, ite_false, List.cons_append]
      rw [InsRouteB.insId hb X Q, map_preSplit_map]; rfl
  | _, _, _, _, _, .wrap h0 h1 hd, X, Q => by
      simp only [Disc.insId, h0, h1, ite_false, List.cons_append]
      rw [InsRoute.insId hd X Q, map_preSplit_map]; rfl
  | _, _, _, _, _, .pairingL h0 h1 h2 hd, X, Q => by
      simp only [Disc.insId, h0, h1, h2, ite_false, ite_true, List.cons_append]
      rw [InsRoute.insId hd X Q, map_preSplit_map]; rfl
  | _, _, _, _, _, .pairingR h0 h1 h2 hd, X, Q => by
      simp only [Disc.insId, h0, h1, h2, ite_false, List.cons_append]
      rw [InsRoute.insId hd X Q, map_preSplit_map]; rfl
  | _, _, _, _, _, .bendFront h0 h1 hd, X, Q => by
      simp only [Disc.insId, h0, h1, ite_false, List.cons_append]
      rw [InsRoute.insId hd X Q, map_preSplit_map]; rfl

theorem InsRouteB.insId : ∀ {b : Body W A} {n : ℕ} {P : List Step} {F : Disc W A} {m : ℕ}, InsRouteB K b n P F m →
    ∀ (X : List W) (Q : List Step), Body.insId K b n X (P ++ Q) = (Disc.insId K F m X Q).map (preSplit P)
  | _, _, _, _, _, .disc h0 hd, X, Q => by
      simp only [Body.insId, h0, ite_true, List.cons_append]
      rw [InsRoute.insId hd X Q, map_preSplit_map]; rfl
  | _, _, _, _, _, .discR h0 hr, X, Q => by
      simp only [Body.insId, h0, ite_false, List.cons_append]
      rw [InsRouteB.insId hr X Q, map_preSplit_map]; rfl
  | _, _, _, _, _, .legR h0 hr, X, Q => by
      simp only [Body.insId, h0, ite_false, List.cons_append]
      rw [InsRouteB.insId hr X Q, map_preSplit_map]; rfl
end

mutual
/-- **The cuts of fronts under a route** are those in the disc at its end. -/
theorem InsRoute.insCut : ∀ {G : Disc W A} {n : ℕ} {P : List Step} {F : Disc W A} {m : ℕ}, InsRoute K G n P F m →
    ∀ (X : List W) (Q : List Step), Disc.insCut K G n X (P ++ Q) = Disc.insCut K F m X Q
  | _, _, _, _, _, .here, X, Q => rfl
  | _, _, _, _, _, .localN h0 h1 hb, X, Q => by
      obtain ⟨s, P', rfl⟩ := hb.ne_nil
      simp only [Disc.insCut, h0, h1, ite_false, List.cons_append]
      rw [← List.cons_append]; exact InsRouteB.insCut hb X Q
  | _, _, _, _, _, .localS h0 h1 hb, X, Q => by
      simp only [Disc.insCut, h0, h1, ite_false, List.cons_append]; exact InsRouteB.insCut hb X Q
  | _, _, _, _, _, .wrap h0 h1 hd, X, Q => by
      simp only [Disc.insCut, h0, h1, ite_false, List.cons_append]; exact InsRoute.insCut hd X Q
  | _, _, _, _, _, .pairingL h0 h1 h2 hd, X, Q => by
      simp only [Disc.insCut, h0, h1, h2, ite_false, ite_true, List.cons_append]; exact InsRoute.insCut hd X Q
  | _, _, _, _, _, .pairingR h0 h1 h2 hd, X, Q => by
      simp only [Disc.insCut, h0, h1, h2, ite_false, List.cons_append]; exact InsRoute.insCut hd X Q
  | _, _, _, _, _, .bendFront h0 h1 hd, X, Q => by
      simp only [Disc.insCut, h0, h1, ite_false, List.cons_append]; exact InsRoute.insCut hd X Q

theorem InsRouteB.insCut : ∀ {b : Body W A} {n : ℕ} {P : List Step} {F : Disc W A} {m : ℕ}, InsRouteB K b n P F m →
    ∀ (X : List W) (Q : List Step), Body.insCut K b n X (P ++ Q) = Disc.insCut K F m X Q
  | _, _, _, _, _, .disc h0 hd, X, Q => by
      simp only [Body.insCut, h0, ite_true, List.cons_append]; exact InsRoute.insCut hd X Q
  | _, _, _, _, _, .discR h0 hr, X, Q => by
      simp only [Body.insCut, h0, ite_false, List.cons_append]; exact InsRouteB.insCut hr X Q
  | _, _, _, _, _, .legR h0 hr, X, Q => by
      simp only [Body.insCut, h0, ite_false, List.cons_append]; exact InsRouteB.insCut hr X Q
end

mutual
/-- **The new bend under a route** is the new bend of the disc at its end, under the path. -/
theorem InsRoute.insNew : ∀ {G : Disc W A} {n : ℕ} {P : List Step} {F : Disc W A} {m : ℕ}, InsRoute K G n P F m →
    ∀ (X : List W), G.insNew K n X = P ++ F.insNew K m X
  | _, _, _, _, _, .here, X => rfl
  | _, _, _, _, _, .localN h0 h1 hb, X => by
      simp only [Disc.insNew, h0, h1, ite_false]; exact InsRouteB.insNew hb X
  | _, _, _, _, _, .localS h0 h1 hb, X => by
      simp only [Disc.insNew, h0, h1, ite_false, List.cons_append]; rw [InsRouteB.insNew hb X]
  | _, _, _, _, _, .wrap h0 h1 hd, X => by
      simp only [Disc.insNew, h0, h1, ite_false, List.cons_append, List.nil_append]; rw [InsRoute.insNew hd X]
  | _, _, _, _, _, .pairingL h0 h1 h2 hd, X => by
      simp only [Disc.insNew, h0, h1, h2, ite_false, ite_true, List.cons_append]; rw [InsRoute.insNew hd X]
  | _, _, _, _, _, .pairingR h0 h1 h2 hd, X => by
      simp only [Disc.insNew, h0, h1, h2, ite_false, List.cons_append]; rw [InsRoute.insNew hd X]
  | _, _, _, _, _, .bendFront h0 h1 hd, X => by
      simp only [Disc.insNew, h0, h1, ite_false, List.cons_append]; rw [InsRoute.insNew hd X]

theorem InsRouteB.insNew : ∀ {b : Body W A} {n : ℕ} {P : List Step} {F : Disc W A} {m : ℕ}, InsRouteB K b n P F m →
    ∀ (X : List W), b.insNew K n X = P ++ F.insNew K m X
  | _, _, _, _, _, .disc h0 hd, X => by
      simp only [Body.insNew, h0, ite_true, List.cons_append]; rw [InsRoute.insNew hd X]
  | _, _, _, _, _, .discR h0 hr, X => by
      simp only [Body.insNew, h0, ite_false, List.cons_append]; rw [InsRouteB.insNew hr X]
  | _, _, _, _, _, .legR h0 hr, X => by
      simp only [Body.insNew, h0, ite_false, List.cons_append]; rw [InsRouteB.insNew hr X]
end

mutual
/-- **The disc at the end of a route with the cup placed** is at the path in the outer disc with the cup placed. -/
theorem InsRoute.famDiscAt : ∀ {G : Disc W A} {n : ℕ} {P : List Step} {F : Disc W A} {m : ℕ}, InsRoute K G n P F m →
    ∀ (X : List W), FamDiscAt (G.insertCup K n X) P (F.insertCup K m X)
  | _, _, _, _, _, .here, X => .self
  | _, _, _, _, _, .localN h0 h1 hb, X => by
      simp only [Disc.insertCup, h0, h1, ite_false]; exact .body (InsRouteB.famDiscAt hb X)
  | _, _, _, _, _, .localS h0 h1 hb, X => by
      simp only [Disc.insertCup, h0, h1, ite_false]; exact .bodyL (InsRouteB.famDiscAt hb X)
  | _, _, _, _, _, .wrap h0 h1 hd, X => by
      simp only [Disc.insertCup, h0, h1, ite_false]; exact .wrap (InsRoute.famDiscAt hd X)
  | _, _, _, _, _, .pairingL h0 h1 h2 hd, X => by
      simp only [Disc.insertCup, h0, h1, h2, ite_false, ite_true]; exact .pairing (InsRoute.famDiscAt hd X)
  | _, _, _, _, _, .pairingR h0 h1 h2 hd, X => by
      simp only [Disc.insertCup, h0, h1, h2, ite_false]; exact .pairing (InsRoute.famDiscAt hd X)
  | _, _, _, _, _, .bendFront h0 h1 hd, X => by
      simp only [Disc.insertCup, h0, h1, ite_false]; exact .bendFront (InsRoute.famDiscAt hd X)

theorem InsRouteB.famDiscAt : ∀ {b : Body W A} {n : ℕ} {P : List Step} {F : Disc W A} {m : ℕ},
    InsRouteB K b n P F m → ∀ (X : List W), FamDiscAtB (b.insertCup K n X) P (F.insertCup K m X)
  | _, _, _, _, _, .disc h0 hd, X => by
      simp only [Body.insertCup, h0, ite_true]; exact .disc (InsRoute.famDiscAt hd X)
  | _, _, _, _, _, .discR h0 hr, X => by
      simp only [Body.insertCup, h0, ite_false]; exact .discR (InsRouteB.famDiscAt hr X)
  | _, _, _, _, _, .legR h0 hr, X => by
      simp only [Body.insertCup, h0, ite_false]; exact .legR (InsRouteB.famDiscAt hr X)
end

mutual
/-- **The position of the cup at the end of a route is allowed**, in a valid disc, and the disc there is valid. -/
theorem InsRoute.placeable : ∀ {G : Disc W A} {n : ℕ} {P : List Step} {F : Disc W A} {m : ℕ}, InsRoute K G n P F m →
    G.Valid K → G.Placeable K n → n ≤ (Disc.front K G).length →
      F.Placeable K m ∧ m ≤ (Disc.front K F).length ∧ F.Valid K
  | _, _, _, _, _, .here, hv, hp, hn => ⟨hp, hn, hv⟩
  | _, _, _, _, _, .localN h0 h1 hb, hv, hp, hn => by
      simp only [Disc.Placeable, h0, h1, false_or] at hp
      simp only [Disc.front] at hn
      exact InsRouteB.placeable hb hv.1 hp hn
  | _, _, _, _, _, .localS h0 h1 hb, hv, hp, hn => by
      simp only [Disc.Placeable, h0, h1, false_or] at hp
      simp only [Disc.front] at hn
      exact InsRouteB.placeable hb hv.1 hp hn
  | _, _, _, _, _, .wrap (Y := Y) (d := d) h0 h1 hd, hv, hp, hn => by
      simp only [Disc.Placeable, h0, h1, false_or] at hp
      obtain ⟨hy, hyd, hpd⟩ := hp
      exact InsRoute.placeable hd hv.1 hpd (by omega)
  | _, n, _, _, _, .pairingL (L := L) (Y := Y) (d := d) h0 h1 h2 hd, hv, hp, hn => by
      simp only [Disc.Placeable, h0, h1, false_or] at hp
      rcases hp with ⟨-, hpd⟩ | ⟨h, -⟩
      · have hf := hv.2.1
        have hl : n ≤ (Disc.front K d).length := by rw [hf]; simp; omega
        exact InsRoute.placeable hd hv.1 hpd hl
      · exact absurd h (by omega)
  | _, n, _, _, _, .pairingR (L := L) (Y := Y) (R := R) (d := d) h0 h1 h2 hd, hv, hp, hn => by
      simp only [Disc.Placeable, h0, h1, false_or] at hp
      rcases hp with ⟨h, -⟩ | ⟨-, hpd⟩
      · exact absurd h (by omega)
      · have hf := hv.2.1
        simp only [Disc.front, List.length_append] at h1
        have hl : n + 2 * Y.length ≤ (Disc.front K d).length := by
          rw [hf]; simp [dualStr]; omega
        exact InsRoute.placeable hd hv.1 hpd hl
  | _, _, _, _, _, .bendFront (d := d) h0 h1 hd, hv, hp, hn => by
      simp only [Disc.Placeable, h0, h1, false_or] at hp
      exact InsRoute.placeable hd hv.1 hp.2 hp.1

theorem InsRouteB.placeable : ∀ {b : Body W A} {n : ℕ} {P : List Step} {F : Disc W A} {m : ℕ},
    InsRouteB K b n P F m → b.Valid K → b.Placeable K n → n ≤ (Body.front K b).length →
      F.Placeable K m ∧ m ≤ (Disc.front K F).length ∧ F.Valid K
  | _, _, _, _, _, .disc h0 hd, hv, hp, hn => by
      simp only [Body.Placeable] at hp
      rcases hp with ⟨-, hpd⟩ | ⟨h, -⟩
      · exact InsRoute.placeable hd hv.1 hpd h0
      · exact absurd h (by omega)
  | _, _, _, _, _, .discR h0 hr, hv, hp, hn => by
      simp only [Body.Placeable] at hp
      rcases hp with ⟨h, -⟩ | ⟨-, hpr⟩
      · exact absurd h h0
      · simp only [Body.front, List.length_append] at hn
        exact InsRouteB.placeable hr hv.2 hpr (by omega)
  | _, _, _, _, _, .legR h0 hr, hv, hp, hn => by
      simp only [Body.Placeable] at hp
      rcases hp with h | h | ⟨-, hpr⟩
      · exact absurd (Or.inl h) h0
      · exact absurd (Or.inr h) h0
      · simp only [Body.front, List.length_append] at hn
        have h3 := fun h => h0 (Or.inl h)
        exact InsRouteB.placeable hr hv hpr (by omega)
end

/-! ## A cup that misses a disc of the family -/

variable (K) in
/-- **The cup misses the disc `F` at the path `p` of `G`**: paths under `p` move with `p`, nothing under `p` is split or
cut, and `F` is at the moved path in `G` with the cup placed. -/
def InsMiss (G : Disc W A) (n : ℕ) (X : List W) (p : List Step) (F : Disc W A) : Prop :=
  (∀ Q, Disc.insT K G n X (p ++ Q) = Disc.insT K G n X p ++ Q) ∧ (∀ Q, Disc.insId K G n X (p ++ Q) = none) ∧
    (∀ Q, Disc.insCut K G n X (p ++ Q) = none) ∧ FamDiscAt (G.insertCup K n X) (Disc.insT K G n X p) F

variable (K) in
/-- The construction (C1) version of `InsMiss`. -/
def InsMissB (b : Body W A) (n : ℕ) (X : List W) (p : List Step) (F : Disc W A) : Prop :=
  (∀ Q, Body.insT K b n X (p ++ Q) = Body.insT K b n X p ++ Q) ∧ (∀ Q, Body.insId K b n X (p ++ Q) = none) ∧
    (∀ Q, Body.insCut K b n X (p ++ Q) = none) ∧ FamDiscAtB (b.insertCup K n X) (Body.insT K b n X p) F

theorem FamDiscAtB.ne_nil : ∀ {b : Body W A} {p : List Step} {F : Disc W A}, FamDiscAtB b p F → ∃ s p', p = s :: p'
  | _, _, _, .disc _ => ⟨_, _, rfl⟩
  | _, _, _, .discR _ => ⟨_, _, rfl⟩
  | _, _, _, .legR _ => ⟨_, _, rfl⟩

theorem insMiss_ends {G : Disc W A} {n : ℕ} {X : List W} {p : List Step} {F : Disc W A} (h : FamDiscAt G p F)
    (h01 : n = 0 ∨ (¬ n = 0 ∧ (Disc.front K G).length ≤ n)) : InsMiss K G n X p F := by
  refine ⟨fun Q => ?_, fun Q => Disc.insId_ends G n X _ h01, fun Q => Disc.insCut_ends G n X _ h01, ?_⟩
  · rw [Disc.insT_ends G n X _ h01, Disc.insT_ends G n X _ h01]
    split_ifs <;> simp
  · rw [Disc.insT_ends G n X _ h01, insertCup_ends G n X h01]
    split_ifs
    · exact .body (.discR (.disc h))
    · exact .body (.disc h)

mutual
/-- **A cup goes down to a disc of the family or misses it.** -/
theorem FamDiscAt.route_or_miss : ∀ {G : Disc W A} {p : List Step} {F : Disc W A}, FamDiscAt G p F →
    ∀ (n : ℕ) (X : List W), (∃ m, InsRoute K G n p F m) ∨ InsMiss K G n X p F
  | G, p, F, h, n, X => by
      by_cases h01 : n = 0 ∨ (¬ n = 0 ∧ (Disc.front K G).length ≤ n)
      · exact Or.inr (insMiss_ends h h01)
      have h0 : ¬ n = 0 := fun h => h01 (Or.inl h)
      have h1 : ¬ (Disc.front K G).length ≤ n := fun h => h01 (Or.inr ⟨h0, h⟩)
      match G, p, h, h1 with
      | _, _, .self, _ => exact Or.inl ⟨n, .here⟩
      | .local q none b, p, .body hb, h1 =>
          rcases FamDiscAtB.route_or_miss hb n X with ⟨m, hr⟩ | ⟨hT, hI, hC, hF⟩
          · exact Or.inl ⟨m, .localN h0 h1 hr⟩
          · obtain ⟨s, p', rfl⟩ := hb.ne_nil
            refine Or.inr ⟨fun Q => ?_, fun Q => ?_, fun Q => ?_, ?_⟩
            · simp only [Disc.insT, h0, h1, ite_false]; exact hT Q
            · simp only [Disc.insId, h0, h1, ite_false]; exact hI Q
            · simp only [Disc.insCut, h0, h1, ite_false, List.cons_append]
              rw [← List.cons_append]; exact hC Q
            · simp only [Disc.insertCup, Disc.insT, h0, h1, ite_false]; exact .body hF
      | .local q (some l) b, _, .bodyL hb, h1 =>
          rcases FamDiscAtB.route_or_miss hb n X with ⟨m, hr⟩ | ⟨hT, hI, hC, hF⟩
          · exact Or.inl ⟨m, .localS h0 h1 hr⟩
          · refine Or.inr ⟨fun Q => ?_, fun Q => ?_, fun Q => ?_, ?_⟩
            · simp only [Disc.insT, h0, h1, ite_false, List.cons_append]; rw [hT Q]
            · simp only [Disc.insId, h0, h1, ite_false, List.cons_append]; rw [hI Q]; rfl
            · simp only [Disc.insCut, h0, h1, ite_false, List.cons_append]; exact hC Q
            · simp only [Disc.insertCup, Disc.insT, h0, h1, ite_false]; exact .bodyL hF
      | .wrap q Y chi d, _, .wrap hd, h1 =>
          rcases FamDiscAt.route_or_miss hd (n - Y.length) X with ⟨m, hr⟩ | ⟨hT, hI, hC, hF⟩
          · exact Or.inl ⟨m, .wrap h0 h1 hr⟩
          · refine Or.inr ⟨fun Q => ?_, fun Q => ?_, fun Q => ?_, ?_⟩
            · simp only [Disc.insT, h0, h1, ite_false, List.cons_append]; rw [hT Q]; simp
            · simp only [Disc.insId, h0, h1, ite_false, List.cons_append]; rw [hI Q]; rfl
            · simp only [Disc.insCut, h0, h1, ite_false, List.cons_append]; exact hC Q
            · simp only [Disc.insertCup, Disc.insT, h0, h1, ite_false]; exact .wrap hF
      | .pairing d L Y R pp, _, .pairing hd, h1 =>
          by_cases h2 : n ≤ L.length
          · rcases FamDiscAt.route_or_miss hd n X with ⟨m, hr⟩ | ⟨hT, hI, hC, hF⟩
            · exact Or.inl ⟨m, .pairingL h0 h1 h2 hr⟩
            · refine Or.inr ⟨fun Q => ?_, fun Q => ?_, fun Q => ?_, ?_⟩
              · simp only [Disc.insT, h0, h1, h2, ite_false, ite_true, List.cons_append]; rw [hT Q]
              · simp only [Disc.insId, h0, h1, h2, ite_false, ite_true, List.cons_append]; rw [hI Q]; rfl
              · simp only [Disc.insCut, h0, h1, h2, ite_false, ite_true, List.cons_append]; exact hC Q
              · simp only [Disc.insertCup, Disc.insT, h0, h1, h2, ite_false, ite_true]; exact .pairing hF
          · rcases FamDiscAt.route_or_miss hd (n + 2 * Y.length) X with ⟨m, hr⟩ | ⟨hT, hI, hC, hF⟩
            · exact Or.inl ⟨m, .pairingR h0 h1 h2 hr⟩
            · refine Or.inr ⟨fun Q => ?_, fun Q => ?_, fun Q => ?_, ?_⟩
              · simp only [Disc.insT, h0, h1, h2, ite_false, List.cons_append]; rw [hT Q]
              · simp only [Disc.insId, h0, h1, h2, ite_false, List.cons_append]; rw [hI Q]; rfl
              · simp only [Disc.insCut, h0, h1, h2, ite_false, List.cons_append]; exact hC Q
              · simp only [Disc.insertCup, Disc.insT, h0, h1, h2, ite_false]; exact .pairing hF
      | .bendFront q d Y, _, .bendFront hd, h1 =>
          rcases FamDiscAt.route_or_miss hd n X with ⟨m, hr⟩ | ⟨hT, hI, hC, hF⟩
          · exact Or.inl ⟨m, .bendFront h0 h1 hr⟩
          · refine Or.inr ⟨fun Q => ?_, fun Q => ?_, fun Q => ?_, ?_⟩
            · simp only [Disc.insT, h0, h1, ite_false, List.cons_append]; rw [hT Q]
            · simp only [Disc.insId, h0, h1, ite_false, List.cons_append]; rw [hI Q]; rfl
            · simp only [Disc.insCut, h0, h1, ite_false, List.cons_append]; exact hC Q
            · simp only [Disc.insertCup, Disc.insT, h0, h1, ite_false]; exact .bendFront hF

/-- The construction (C1) version of `FamDiscAt.route_or_miss`. -/
theorem FamDiscAtB.route_or_miss : ∀ {b : Body W A} {p : List Step} {F : Disc W A}, FamDiscAtB b p F →
    ∀ (n : ℕ) (X : List W), (∃ m, InsRouteB K b n p F m) ∨ InsMissB K b n X p F
  | .disc d r, _, _, .disc hd, n, X => by
      by_cases h0 : n ≤ (Disc.front K d).length
      · rcases FamDiscAt.route_or_miss hd n X with ⟨m, hr⟩ | ⟨hT, hI, hC, hF⟩
        · exact Or.inl ⟨m, .disc h0 hr⟩
        · refine Or.inr ⟨fun Q => ?_, fun Q => ?_, fun Q => ?_, ?_⟩
          · simp only [Body.insT, h0, ite_true, List.cons_append]; rw [hT Q]
          · simp only [Body.insId, h0, ite_true, List.cons_append]; rw [hI Q]; rfl
          · simp only [Body.insCut, h0, ite_true, List.cons_append]; exact hC Q
          · simp only [Body.insertCup, Body.insT, h0, ite_true]; exact .disc hF
      · refine Or.inr ⟨fun Q => ?_, fun Q => ?_, fun Q => ?_, ?_⟩
        · simp [Body.insT, h0]
        · simp [Body.insId, h0]
        · simp [Body.insCut, h0]
        · simp only [Body.insertCup, Body.insT, h0, ite_false]; exact .disc hd
  | .disc d r, _, _, .discR hr, n, X => by
      by_cases h0 : n ≤ (Disc.front K d).length
      · refine Or.inr ⟨fun Q => ?_, fun Q => ?_, fun Q => ?_, ?_⟩
        · simp [Body.insT, h0]
        · simp [Body.insId, h0]
        · simp [Body.insCut, h0]
        · simp only [Body.insertCup, Body.insT, h0, ite_true]; exact .discR hr
      · rcases FamDiscAtB.route_or_miss hr (n - (Disc.front K d).length) X with ⟨m, h'⟩ | ⟨hT, hI, hC, hF⟩
        · exact Or.inl ⟨m, .discR h0 h'⟩
        · refine Or.inr ⟨fun Q => ?_, fun Q => ?_, fun Q => ?_, ?_⟩
          · simp only [Body.insT, h0, ite_false, List.cons_append]; rw [hT Q]
          · simp only [Body.insId, h0, ite_false, List.cons_append]; rw [hI Q]; rfl
          · simp only [Body.insCut, h0, ite_false, List.cons_append]; exact hC Q
          · simp only [Body.insertCup, Body.insT, h0, ite_false]; exact .discR hF
  | .leg w r, _, _, .legR hr, n, X => by
      by_cases h0 : n < w.length ∨ (n = w.length ∧ r.headLeg)
      · refine Or.inr ⟨fun Q => ?_, fun Q => ?_, fun Q => ?_, ?_⟩
        · simp [Body.insT, h0]
        · simp [Body.insId, h0]
        · simp [Body.insCut, h0]
        · simp only [Body.insertCup, Body.insT, h0, ite_true]; exact .legR (.discR (.legR hr))
      · rcases FamDiscAtB.route_or_miss hr (n - w.length) X with ⟨m, h'⟩ | ⟨hT, hI, hC, hF⟩
        · exact Or.inl ⟨m, .legR h0 h'⟩
        · refine Or.inr ⟨fun Q => ?_, fun Q => ?_, fun Q => ?_, ?_⟩
          · simp only [Body.insT, h0, ite_false, List.cons_append]; rw [hT Q]
          · simp only [Body.insId, h0, ite_false, List.cons_append]; rw [hI Q]; rfl
          · simp only [Body.insCut, h0, ite_false, List.cons_append]; exact hC Q
          · simp only [Body.insertCup, Body.insT, h0, ite_false]; exact .legR hF
end

/-! ## The entries -/

section Entries

variable {π : Type} {isDisc : π → Bool} {splitAt : ℕ → π → Option (π × π)} {cutAt : ℕ → ℕ → π → Option (π × π)}

/-- An entry with its path inside the term of the disc joined to the position of the disc. -/
def normE (e : List Step × List W × (List Step × ℕ × π)) : List Step × List W × (List Step × ℕ × π) :=
  (e.1 ++ e.2.2.1, e.2.1, ([], e.2.2.2))

/-- Entries moved under a prefix of steps of their positions. -/
def prefG (pre : List Step) (es : List (List Step × List W × (List Step × ℕ × π))) :
    List (List Step × List W × (List Step × ℕ × π)) :=
  es.map fun e => (pre ++ e.1, e.2)

/-- **An entry is moved through its full path.** -/
theorem insEnt_normE (d : Disc W A) (n : ℕ) (X : List W) (e : List Step × List W × (List Step × ℕ × π)) :
    insEnt K isDisc splitAt cutAt d n X (normE e) = insEnt K isDisc splitAt cutAt d n X e := by
  simp [insEnt, normE]

theorem insEL_append (d : Disc W A) (n : ℕ) (X : List W) (k : List Step × ℕ × π)
    (E₁ E₂ : List (List Step × List W × (List Step × ℕ × π))) :
    insEL K isDisc splitAt cutAt d n X k (E₁ ++ E₂) =
      (d.insNew K n X, X, k) :: (E₁.flatMap (insEnt K isDisc splitAt cutAt d n X) ++
        E₂.flatMap (insEnt K isDisc splitAt cutAt d n X)) := by
  simp [insEL, List.flatMap_append]

/-- **An entry under a route is moved as in the disc at its end**, under the path. -/
theorem insEnt_route {G : Disc W A} {n : ℕ} {P : List Step} {F : Disc W A} {m : ℕ} (hr : InsRoute K G n P F m)
    (X : List W) (e : List Step × List W × (List Step × ℕ × π)) :
    insEnt K isDisc splitAt cutAt G n X (P ++ e.1, e.2) = prefG P (insEnt K isDisc splitAt cutAt F m X e) := by
  unfold insEnt
  simp only [List.append_assoc, hr.insT, hr.insId, hr.insCut]
  split_ifs
  · rcases (Disc.insCut K F m X (e.1 ++ e.2.2.1)).bind (fun k => cutAt k X.length e.2.2.2.2) with _ | pr <;>
      simp [prefG]
  · rcases hs : Disc.insId K F m X (e.1 ++ e.2.2.1) with _ | s
    · simp [prefG]
    · rcases hp : splitAt s.2.2 e.2.2.2.2 with _ | pr <;> simp [preSplit, hp, prefG]

/-- **An entry under a disc the cup misses moves with the disc.** -/
theorem insEnt_miss {G : Disc W A} {n : ℕ} {X : List W} {p : List Step} {F : Disc W A} (hm : InsMiss K G n X p F)
    (e : List Step × List W × (List Step × ℕ × π)) :
    insEnt K isDisc splitAt cutAt G n X (p ++ e.1, e.2) =
      [(Disc.insT K G n X p ++ (e.1 ++ e.2.2.1), e.2.1, ([], e.2.2.2))] := by
  obtain ⟨hT, hI, hC, -⟩ := hm
  unfold insEnt
  simp only [List.append_assoc, hT, hI, hC, Option.bind_none]
  split_ifs <;> rfl

end Entries

end SymPlGH.Paper.Section14Composite
