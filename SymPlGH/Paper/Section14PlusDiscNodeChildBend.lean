module

public import SymPlGH.Paper.Section14PlusDiscNodeChildPair

/-!
# The disc inside the construction of a bend after the cups placed later (Section 14.10, Lemma 14.47)

The construction (C1) of a bend is a string `X` of legs followed by the disc of the node bent. A cup placed inside the
string `X` splits its legs around the cup; a cup placed at the end of the string or later goes into the disc. So after
the cups placed later the construction is legs and cups followed by the disc with its own history
(`BodyInsE.legDisc`), the places of the string staying in the legs and cups, those of the disc following them.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Paper.Section14Record

variable {W A : Type} {K : Kinds W A} {π : Type} {isDisc : π → Bool}
  {splitAt : ℕ → π → Option (π × π)} {cutAt : ℕ → ℕ → π → Option (π × π)}

local notation "𝓔" => List (List Step × List W × (List Step × ℕ × π))

/-- **A construction (C1) whose last item is a string of legs that is not empty.** -/
def Body.TailLeg : Body W A → Prop
  | .nil => False
  | .leg w .nil => w ≠ []
  | .leg _ r => Body.TailLeg r
  | .disc _ r => Body.TailLeg r

theorem Body.TailLeg.ne_nil {b : Body W A} (h : b.TailLeg) : b ≠ .nil := by
  rintro rfl; exact h

theorem Body.tailLeg_of_leg {w : List W} {r : Body W A} (hr : r ≠ .nil) (h : (Body.leg w r).TailLeg) : r.TailLeg := by
  cases r with
  | nil => exact absurd rfl hr
  | disc _ _ => exact h
  | leg _ _ => exact h

theorem Body.tailLeg_leg {w : List W} {r : Body W A} (h : r.TailLeg) : (Body.leg w r).TailLeg := by
  cases r with
  | nil => exact absurd h id
  | disc _ _ => exact h
  | leg _ _ => exact h

theorem Body.TailLeg.front_pos : ∀ {b : Body W A}, b.TailLeg → 0 < (Body.front K b).length
  | .nil, h => absurd h id
  | .leg w r, h => by
      by_cases hr : r = .nil
      · subst hr; simp only [Body.front, List.length_append]; have := List.length_pos_of_ne_nil h; omega
      · have : 0 < (Body.front K r).length := Body.TailLeg.front_pos (Body.tailLeg_of_leg hr h)
        simp only [Body.front, List.length_append]; omega
  | .disc d r, h => by
      have : 0 < (Body.front K r).length := Body.TailLeg.front_pos (b := r) h
      simp only [Body.front, List.length_append]; omega

/-- The legs and cups before the disc: a single string of legs, or a construction ending in a string of legs. -/
def LegsPre (X0 : List W) (b : Body W A) : Prop := b = .leg X0 .nil ∨ b.TailLeg

theorem LegsPre.tail {X0 : List W} {b : Body W A} (h : LegsPre X0 b) (hne : ∀ w r, b = .leg w r → r ≠ .nil) :
    b.TailLeg := by
  rcases h with rfl | h
  · exact absurd rfl (hne X0 .nil rfl)
  · exact h

/-- **A cup inside the legs and cups before a construction goes into them**; the paths into the construction after them
move past the new items, nothing there being split or cut. -/
theorem LegsPre.insertCup_append {X0 : List W} : ∀ {b : Body W A}, LegsPre X0 b → ∀ (T : Body W A) {n : ℕ}
    (X : List W), n < (Body.front K b).length →
    (b.append T).insertCup K n X = (b.insertCup K n X).append T ∧ (b.insertCup K n X).TailLeg ∧
    ∀ Q, Body.insT K (b.append T) n X (tensRs b.items.length ++ Q) =
        tensRs (b.insertCup K n X).items.length ++ Q ∧
      Body.insId K (b.append T) n X (tensRs b.items.length ++ Q) = none ∧
      Body.insCut K (b.append T) n X (tensRs b.items.length ++ Q) = none
  | .nil, h, _, _, _, _ => by rcases h with h | h <;> [cases h; exact absurd h id]
  | .leg w r, h, T, n, X, hn => by
      by_cases hr : r = .nil
      · subst hr
        have hw : n < w.length := by simpa [Body.front] using hn
        have hc : n < w.length ∨ (n = w.length ∧ T.headLeg) := Or.inl hw
        have hc' : n < w.length ∨ (n = w.length ∧ (Body.nil : Body W A).headLeg) := Or.inl hw
        refine ⟨?_, ?_, fun Q => ?_⟩
        · simp only [Body.append, Body.insertCup, hc, hc', ite_true]
        · simp only [Body.insertCup, hc', ite_true]
          show Body.TailLeg (Body.leg (w.take n) (Body.disc (Disc.bend X) (Body.leg (w.drop n) .nil)))
          show w.drop n ≠ []
          simp; omega
        · simp only [Body.append, Body.insertCup, Body.insT, Body.insId, Body.insCut, hc, hc', ite_true,
            Body.items, List.length_cons, List.length_nil, tensRs, List.cons_append, List.nil_append]
          exact ⟨by simp, by simp, by simp⟩
      · have hT : r.TailLeg := by
          rcases h with h | h
          · cases h; exact absurd rfl hr
          · exact Body.tailLeg_of_leg hr h
        have hhl : (r.append T).headLeg = r.headLeg := Body.headLeg_append r T hr
        simp only [Body.front, List.length_append] at hn
        by_cases hc : n < w.length ∨ (n = w.length ∧ r.headLeg)
        · have hc1 : n < w.length ∨ (n = w.length ∧ (r.append T).headLeg) := by rwa [hhl]
          refine ⟨?_, ?_, fun Q => ?_⟩
          · simp only [Body.append, Body.insertCup, hc, hc1, ite_true]
          · simp only [Body.insertCup, hc, ite_true]
            exact Body.tailLeg_leg (w := w.take n) (r := .disc _ _) (Body.tailLeg_leg hT)
          · simp only [Body.append, Body.insertCup, Body.insT, Body.insId, Body.insCut, hc, hc1, ite_true,
              Body.items, List.length_cons, tensRs, List.cons_append]
            exact ⟨by simp, by simp, by simp⟩
        · have hc1 : ¬ (n < w.length ∨ (n = w.length ∧ (r.append T).headLeg)) := by rwa [hhl]
          obtain ⟨e1, e2, e3⟩ := LegsPre.insertCup_append (X0 := X0) (Or.inr hT) T X (n := n - w.length) (by omega)
          refine ⟨?_, ?_, fun Q => ?_⟩
          · simp only [Body.append, Body.insertCup, hc, hc1, ite_false, e1]
          · simp only [Body.insertCup, hc, ite_false]
            exact Body.tailLeg_leg e2
          · obtain ⟨f1, f2, f3⟩ := e3 Q
            simp only [Body.append, Body.insertCup, Body.insT, Body.insId, Body.insCut, hc, hc1, ite_false,
              Body.items, List.length_cons, tensRs, List.cons_append, f1, f2, f3, Option.map_none]
            exact ⟨trivial, trivial, trivial⟩
  | .disc d r, h, T, n, X, hn => by
      have hT : r.TailLeg := by
        rcases h with h | h
        · cases h
        · exact h
      simp only [Body.front, List.length_append] at hn
      by_cases hc : n ≤ (Disc.front K d).length
      · refine ⟨?_, ?_, fun Q => ?_⟩
        · simp only [Body.append, Body.insertCup, hc, ite_true]
        · simp only [Body.insertCup, hc, ite_true]
          exact hT
        · simp only [Body.append, Body.insertCup, Body.insT, Body.insId, Body.insCut, hc, ite_true, Body.items,
            List.length_cons, tensRs, List.cons_append]
          exact ⟨by simp, by simp, by simp⟩
      · obtain ⟨e1, e2, e3⟩ := LegsPre.insertCup_append (X0 := X0) (Or.inr hT) T X (n := n - (Disc.front K d).length)
          (by omega)
        refine ⟨?_, ?_, fun Q => ?_⟩
        · simp only [Body.append, Body.insertCup, hc, ite_false, e1]
        · simp only [Body.insertCup, hc, ite_false]
          exact e2
        · obtain ⟨f1, f2, f3⟩ := e3 Q
          simp only [Body.append, Body.insertCup, Body.insT, Body.insId, Body.insCut, hc, ite_false, Body.items,
            List.length_cons, tensRs, List.cons_append, f1, f2, f3, Option.map_none]
          exact ⟨trivial, trivial, trivial⟩

/-- **A cup at the end of the legs and cups or later goes into the disc after them**, along a route. -/
theorem LegsPre.insertCup_disc {X0 : List W} : ∀ {b : Body W A}, LegsPre X0 b → ∀ (Fa : Disc W A) {n : ℕ}
    (X : List W), (Body.front K b).length ≤ n → n - (Body.front K b).length ≤ (Fa.front K).length →
    (b.append (.disc Fa .nil)).insertCup K n X =
        b.append (.disc (Fa.insertCup K (n - (Body.front K b).length) X) .nil) ∧
      InsRouteB K (b.append (.disc Fa .nil)) n (tensRs b.items.length ++ [Step.tens_l]) Fa
        (n - (Body.front K b).length)
  | .nil, h, _, _, _, _, _ => by rcases h with h | h <;> [cases h; exact absurd h id]
  | .leg w r, h, Fa, n, X, hn, hm => by
      by_cases hr : r = .nil
      · subst hr
        have hw : w.length ≤ n := by simpa [Body.front] using hn
        have hm' : n - w.length ≤ (Fa.front K).length := by simpa [Body.front] using hm
        have hc : ¬ (n < w.length ∨ (n = w.length ∧ (Body.disc Fa .nil : Body W A).headLeg)) := by
          simp [Body.headLeg]; omega
        refine ⟨?_, ?_⟩
        · simp only [Body.append, Body.insertCup, hc, ite_false, hm', ite_true]
          simp [Body.front]
        · simpa [Body.append, Body.items, tensRs, Body.front] using
            (InsRouteB.legR (K := K) (r := .disc Fa .nil) hc (.disc hm' .here))
      · have hT : r.TailLeg := by
          rcases h with h | h
          · cases h; exact absurd rfl hr
          · exact Body.tailLeg_of_leg hr h
        have hpos := hT.front_pos (K := K)
        simp only [Body.front, List.length_append] at hn hm
        have hc : ¬ (n < w.length ∨ (n = w.length ∧ (r.append (.disc Fa .nil)).headLeg)) := by omega
        obtain ⟨e1, e2⟩ := LegsPre.insertCup_disc (X0 := X0) (Or.inr hT) Fa X (n := n - w.length) (by omega)
          (by omega)
        have hsub : n - w.length - (Body.front K r).length = n - (w.length + (Body.front K r).length) := by omega
        refine ⟨?_, ?_⟩
        · simp only [Body.append, Body.insertCup, hc, ite_false, e1, Body.front, List.length_append, hsub]
        · have := InsRouteB.legR (K := K) (w := w) hc e2
          simpa [Body.append, Body.items, tensRs, Body.front, hsub] using this
  | .disc d r, h, Fa, n, X, hn, hm => by
      have hT : r.TailLeg := by
        rcases h with h | h
        · cases h
        · exact h
      have hpos := hT.front_pos (K := K)
      simp only [Body.front, List.length_append] at hn hm
      have hc : ¬ n ≤ (Disc.front K d).length := by omega
      obtain ⟨e1, e2⟩ := LegsPre.insertCup_disc (X0 := X0) (Or.inr hT) Fa X (n := n - (Disc.front K d).length)
        (by omega) (by omega)
      have hsub : n - (Disc.front K d).length - (Body.front K r).length =
          n - ((Disc.front K d).length + (Body.front K r).length) := by omega
      refine ⟨?_, ?_⟩
      · simp only [Body.append, Body.insertCup, hc, ite_false, e1, Body.front, List.length_append, hsub]
      · have := InsRouteB.discR (K := K) (d := d) hc e2
        simpa [Body.append, Body.items, tensRs, Body.front, hsub] using this

theorem bodyInsEnt_route' {b : Body W A} {n : ℕ} {P : List Step} {F : Disc W A} {m : ℕ} (hr : InsRouteB K b n P F m)
    (X : List W) (e : List Step × List W × (List Step × ℕ × π)) :
    bodyInsEnt K isDisc splitAt cutAt b n X (P ++ e.1, e.2) = prefG P (insEnt K isDisc splitAt cutAt F m X e) := by
  unfold bodyInsEnt insEnt
  simp only [List.append_assoc, hr.insT, hr.insId, hr.insCut]
  split_ifs
  · rcases (Disc.insCut K F m X (e.1 ++ e.2.2.1)).bind (fun k => cutAt k X.length e.2.2.2.2) with _ | pr <;>
      simp [prefG]
  · rcases hs : Disc.insId K F m X (e.1 ++ e.2.2.1) with _ | s
    · simp [prefG]
    · rcases hp : splitAt s.2.2 e.2.2.2.2 with _ | pr <;> simp [preSplit, hp, prefG]

theorem InsRouteB.under {b : Body W A} {F : Disc W A} {p : List Step} {n m : ℕ} {Ea E : 𝓔}
    (hr : InsRouteB K b n p F m) (X : List W) (k : List Step × ℕ × π)
    (hu : ∀ e ∈ Ea, UnderE p e E) :
    ∀ e ∈ insEL K isDisc splitAt cutAt F m X k Ea, UnderE p e (bodyInsEL K isDisc splitAt cutAt b n X k E) := by
  intro e he
  simp only [insEL, List.mem_cons, List.mem_flatMap] at he
  rcases he with rfl | ⟨e1, he1, he⟩
  · refine ⟨(b.insNew K n X, X, k), List.mem_cons_self, ?_, rfl, rfl⟩
    simp [hr.insNew X]
  · obtain ⟨e0, he0, h1, h2, h3⟩ := hu e1 he1
    have hE : bodyInsEnt K isDisc splitAt cutAt b n X e0 =
        prefG p (insEnt K isDisc splitAt cutAt F m X e1) := by
      rw [← bodyInsEnt_normE, normE_of_underE h1 h2 h3, bodyInsEnt_route' hr X, insEnt_normE]
    refine ⟨(p ++ e.1, e.2), ?_, by simp, rfl, rfl⟩
    simp only [bodyInsEL, List.mem_cons, List.mem_flatMap]
    exact Or.inr ⟨e0, he0, by rw [hE]; exact List.mem_map.mpr ⟨e, he, rfl⟩⟩

theorem front_append_disc (b : Body W A) (Fa : Disc W A) :
    (Body.front K (b.append (.disc Fa .nil))).length = (Body.front K b).length + (Fa.front K).length := by
  rw [Body.front_append]; simp [Body.front]

/-- **The construction of a bend after the cups placed later**: legs and cups before the disc of the node bent, the disc
with its own history; the places of the string stay before the disc, those of the disc follow the legs and cups by the
map of its history, its entries under its path. -/
theorem BodyInsE.legDisc {X0 : List W} {da : Disc W A} {E Ea0 : 𝓔}
    (hv : (Body.leg X0 (.disc da .nil)).Valid K) (hu : ∀ e ∈ Ea0, UnderE [Step.tens_r, Step.tens_l] e E) :
    ∀ {B : Body W A} {EB : 𝓔} {τ : ℕ → ℕ},
      BodyInsE K isDisc splitAt cutAt (.leg X0 (.disc da .nil)) E B EB τ →
      ∃ (Bpre : Body W A) (Fa : Disc W A) (τa : ℕ → ℕ) (Ea : 𝓔), B = Bpre.append (.disc Fa .nil) ∧ LegsPre X0 Bpre ∧
        DiscInsE K isDisc splitAt cutAt da Ea0 Fa Ea τa ∧ X0.length ≤ (Body.front K Bpre).length ∧
        (∀ j < X0.length, τ j < (Body.front K Bpre).length) ∧
        (∀ j, X0.length ≤ j → τ j = (Body.front K Bpre).length + τa (j - X0.length)) ∧
        (∀ e ∈ Ea, UnderE (tensRs Bpre.items.length ++ [Step.tens_l]) e EB) ∧ B.Valid K
  | _, _, _, .refl _ _ => by
      refine ⟨.leg X0 .nil, da, id, Ea0, rfl, Or.inl rfl, .refl _ _, by simp [Body.front], fun j hj => by
        simpa [Body.front] using hj, fun j hj => by simp [Body.front]; omega, ?_, hv⟩
      simpa [Body.items, tensRs] using hu
  | _, _, _, .cup n X k hprev hp hn hX => by
      obtain ⟨Bpre, Fa, τa, Ea, rfl, hL, hFa, hX0, hτl, hτr, hE, hvB⟩ := BodyInsE.legDisc hv hu hprev
      have hvB' := Body.valid_insertCup _ n X hX hvB hp
      have hfr := front_append_disc (K := K) Bpre Fa
      by_cases hlt : n < (Body.front K Bpre).length
      · obtain ⟨e1, e2, e3⟩ := LegsPre.insertCup_append hL (.disc Fa .nil) X hlt
        have hlen := len_body_front_insertCup _ n X hp hn
        rw [e1, front_append_disc, hfr] at hlen
        refine ⟨Bpre.insertCup K n X, Fa, τa, Ea, e1, Or.inr e2, hFa, by omega, fun j hj => ?_, fun j hj => ?_,
          fun e he => ?_, e1 ▸ hvB'⟩
        · have := hτl j hj; simp only [Function.comp_apply, insShift]; split_ifs <;> omega
        · have := hτr j hj; simp only [Function.comp_apply, insShift, this]; split_ifs <;> omega
        · obtain ⟨e0, he0, h1, h2, h3⟩ := hE e he
          obtain ⟨f1, f2, f3⟩ := e3 ([Step.tens_l] ++ (e.1 ++ e.2.2.1))
          have hn0 : normE e0 = (tensRs Bpre.items.length ++ ([Step.tens_l] ++ (e.1 ++ e.2.2.1)), e.2.1,
              ([], e.2.2.2)) := by
            simp only [normE, h1, h2, h3, List.append_assoc]
          have hE' : bodyInsEnt K isDisc splitAt cutAt (Bpre.append (.disc Fa .nil)) n X e0 =
              [(tensRs (Bpre.insertCup K n X).items.length ++ ([Step.tens_l] ++ (e.1 ++ e.2.2.1)), e.2.1,
                ([], e.2.2.2))] := by
            rw [← bodyInsEnt_normE, hn0]
            unfold bodyInsEnt
            simp only [List.append_nil, f1, f2, f3, Option.bind_none]
            split_ifs <;> rfl
          refine ⟨(tensRs (Bpre.insertCup K n X).items.length ++ ([Step.tens_l] ++ (e.1 ++ e.2.2.1)), e.2.1,
            ([], e.2.2.2)), ?_, by simp, rfl, rfl⟩
          simp only [bodyInsEL, List.mem_cons, List.mem_flatMap]
          exact Or.inr ⟨e0, he0, by rw [hE']; exact List.mem_singleton_self _⟩
      · have hge : (Body.front K Bpre).length ≤ n := Nat.le_of_not_lt hlt
        have hm : n - (Body.front K Bpre).length ≤ (Fa.front K).length := by rw [hfr] at hn; omega
        obtain ⟨e1, hr⟩ := LegsPre.insertCup_disc hL Fa X hge hm
        obtain ⟨hpF, hmF, -⟩ := hr.placeable hvB hp hn
        refine ⟨Bpre, Fa.insertCup K (n - (Body.front K Bpre).length) X, insShift (n - (Body.front K Bpre).length)
          (2 * X.length) ∘ τa, insEL K isDisc splitAt cutAt Fa (n - (Body.front K Bpre).length) X k Ea, e1, hL,
          .cup _ X k hFa hpF hmF hX, hX0, fun j hj => ?_, fun j hj => ?_, hr.under X k hE, e1 ▸ hvB'⟩
        · have := hτl j hj; simp only [Function.comp_apply, insShift]; split_ifs <;> omega
        · have := hτr j hj; simp only [Function.comp_apply, insShift, this]; split_ifs <;> omega

end SymPlGH.Paper.Section14Composite

namespace SymPlGH.Paper.Section14Composite

variable {W A : Type}

theorem famDiscAtB_append_disc (Fa : Disc W A) : ∀ (b : Body W A),
    FamDiscAtB (b.append (.disc Fa .nil)) (tensRs b.items.length ++ [Step.tens_l]) Fa
  | .nil => by simpa [Body.append, Body.items, tensRs] using (FamDiscAtB.disc (r := .nil) (.self (d := Fa)))
  | .disc d r => by
      simpa [Body.append, Body.items, tensRs] using (FamDiscAtB.discR (d := d) (famDiscAtB_append_disc Fa r))
  | .leg w r => by
      simpa [Body.append, Body.items, tensRs] using (FamDiscAtB.legR (w := w) (famDiscAtB_append_disc Fa r))

end SymPlGH.Paper.Section14Composite

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter} {ext : ExtLetterEs}
  {Δr : Disc Letter (Section14Composite.Piece P)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐊" => plusKinds Cat r.program

/-- **The child of a bend, in the inner image of the disc of the node**: the inner image is the construction with the
same local tensor in its port, its legs and cups before the disc of the child with its own history; the places of the
string stay in the legs and cups, those of the disc of the child follow them; the disc of the child at its place in the
disc of the root. Where the disc of the node is valid. -/
theorem Record.dLink_child_bend_exact {i o a k : ℕ} (he : r.exprs[i]? = some (.bend a k)) {Pth : List Step}
    {F : Disc Letter (Section14Composite.Piece P)} {σ : ℕ → ℕ} {E' : List LetterEntry}
    (hlink : Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E')
    (hv : ∀ Δ, (Record.partsAt' Cat leg cands K r i).disc = some Δ → Δ.Valid (𝐊)) :
    ∃ (da : Disc Letter (Section14Composite.Piece P)) (Z : List Letter) (l : Term Letter (Section14Composite.Piece P))
      (X0 : List Letter) (G : Disc Letter (Section14Composite.Piece P)) (Wp : List Step) (s τ : ℕ → ℕ)
      (Bpre : Body Letter (Section14Composite.Piece P)) (Fa : Disc Letter (Section14Composite.Piece P))
      (τa : ℕ → ℕ) (Ea : List LetterEntry),
      (Record.partsAt' Cat leg cands K r a).disc = some da ∧
      (Record.partsAt' Cat leg cands K r i).disc = some (.local Z (some l) (.leg X0 (.disc da .nil))) ∧
      EndWrap (𝐊) G F Wp s ∧ G = .local Z (some l) (Bpre.append (.disc Fa .nil)) ∧ LegsPre X0 Bpre ∧
      (∀ j < X0.length + (da.front (𝐊)).length, σ j = s (τ j)) ∧
      (∀ j < X0.length + (da.front (𝐊)).length, τ j < (G.front (𝐊)).length) ∧
      BodyInsAt (𝐊) (.leg X0 (.disc da .nil)) (Bpre.append (.disc Fa .nil)) τ ∧
      X0.length ≤ (Body.front (𝐊) Bpre).length ∧ (∀ j < X0.length, τ j < (Body.front (𝐊) Bpre).length) ∧
      (∀ j, X0.length ≤ j → τ j = (Body.front (𝐊) Bpre).length + τa (j - X0.length)) ∧
      Record.DLinkDisc Cat K r leg cands ext Δr a (Record.childOff Cat K r i [Step.compR, Step.tens_r] o)
        (Pth ++ Wp ++ [Step.compR] ++ tensRs Bpre.items.length ++ [Step.tens_l]) Fa τa Ea := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨Δi, hΔi, hF, hh, hroot⟩ := hlink
  have hvi := hv _ hΔi
  have hΔi0 := hΔi
  have hP := partsAt'_eq_env Cat leg cands K r i hi
  rw [he', nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)] at hP
  rw [hP] at hΔi
  simp only [nodeParts] at hΔi
  rcases hA : (Record.envParts' Cat leg cands K r i a).disc with _ | da <;>
    rcases hC : (r.exprLegs K a).bind (fun la => splitItems r.program k la.1) with _ | c <;>
    simp only [hA, hC, discParts, Option.some.injEq, reduceCtorEq] at hΔi
  obtain ⟨ha, hda'⟩ := envParts'_disc Cat leg cands K r hA
  subst hΔi
  have hmem : ∀ e ∈ (Record.letterEs' Cat K r leg cands ext a (Record.childOff Cat K r i [Step.compR, Step.tens_r] o)).1,
      ([Step.compR, Step.tens_r, Step.tens_l] ++ e.1, e.2) ∈ (Record.letterEs' Cat K r leg cands ext i o).1 := by
    intro e he
    rw [Record.letterEs', dite_eq_left_of_eq_true (eq_true hi)]
    simp only [he', ha, dite_true]
    split
    · simp only [prefL, List.mem_cons, List.mem_map]
      exact Or.inr (Or.inr (Or.inr ⟨e, he, rfl⟩))
    · simp only [prefL, List.mem_map]
      exact ⟨e, he, rfl⟩
  obtain ⟨G, EG, Wp, s, τ, hw, hin, hσ, hEG⟩ := DiscInsE.inner hh
  obtain ⟨B, Eb, rfl, hB, hEb, -⟩ := DiscInnerE.localS
    (Eb0 := prefL [Step.tens_r, Step.tens_l]
      (Record.letterEs' Cat K r leg cands ext a (Record.childOff Cat K r i [Step.compR, Step.tens_r] o)).1)
    (El0 := []) (fun e he => by
      simp only [prefL, List.mem_map] at he
      obtain ⟨e', he', rfl⟩ := he
      exact ⟨_, hmem e' he', by simp, rfl, rfl⟩) (fun e he => by simp at he) hin
  obtain ⟨Bpre, Fa, τa, Ea, rfl, hL, hFa, hX0, hτl, hτr, hE, -⟩ := BodyInsE.legDisc
    (Ea0 := (Record.letterEs' Cat K r leg cands ext a (Record.childOff Cat K r i [Step.compR, Step.tens_r] o)).1)
    hvi.1 (fun e he => underE_pref (List.mem_map.mpr ⟨e, he, rfl⟩)) hB
  have hfr : ((Disc.local (discLetters Cat r.program c.2)
      (some (.tensor (.atom ((𝐊).cup (discLetters Cat r.program (dualItems c.1))))
        (.ident (discLetters Cat r.program c.2))))
      (.leg (discLetters Cat r.program (dualItems c.1)) (.disc da .nil))).front (𝐊)).length =
      (discLetters Cat r.program (dualItems c.1)).length + (da.front (𝐊)).length := by
    simp [Disc.front, Body.front]
  refine ⟨da, _, _, _, _, Wp, s, τ, Bpre, Fa, τa, Ea, hda', hΔi0, hw, rfl, hL,
    fun j hj => hσ j (by rw [hfr]; exact hj), fun j hj => (hin.toE.toAt.slot (by rw [hfr]; exact hj)).1,
    hB.toAt, hX0, hτl, hτr, da, hda', ?_, hFa, fun e he => ?_⟩
  · have := FamDiscAt.trans' (FamDiscAt.trans' hF hw.famDiscAt) (.bodyL (l := _) (p := _) (famDiscAtB_append_disc Fa Bpre))
    simpa [List.append_assoc] using this
  · have h1 := UnderE.trans (UnderE.trans (hE e he) hEb) hEG
    obtain ⟨e0, he0, k1, k2, k3⟩ := UnderE.trans h1 hroot
    exact ⟨e0, he0, by rw [k1]; simp, k2, k3⟩

end SymPlGH.Paper.Section14Record

/-! ## The construction of a node that is its disc alone -/

namespace SymPlGH.Paper.Section14Composite

variable {W A : Type} {K : Kinds W A} {π : Type} {isDisc : π → Bool}
  {splitAt : ℕ → π → Option (π × π)} {cutAt : ℕ → ℕ → π → Option (π × π)}

theorem famDiscAtB_append_discT (F : Disc W A) (T : Body W A) : ∀ (b : Body W A),
    FamDiscAtB (b.append (.disc F T)) (tensRs b.items.length ++ [Step.tens_l]) F
  | .nil => by simpa [Body.append, Body.items, tensRs] using (FamDiscAtB.disc (r := T) (.self (d := F)))
  | .disc d r => by
      simpa [Body.append, Body.items, tensRs] using (FamDiscAtB.discR (d := d) (famDiscAtB_append_discT F T r))
  | .leg w r => by
      simpa [Body.append, Body.items, tensRs] using (FamDiscAtB.legR (w := w) (famDiscAtB_append_discT F T r))

/-- **A history of a construction (C1) of one disc is the history of the disc**: the construction stays the disc alone,
its entries the entries of the disc under `[tens_l]`. -/
theorem BodyInsE.single {Δ : Disc W A} {Ed : List (List Step × List W × (List Step × ℕ × π))}
    {b0 : Body W A} {E0 : List (List Step × List W × (List Step × ℕ × π))}
    (hb0 : b0 = .disc Δ .nil) (hE0 : E0 = prefG [Step.tens_l] Ed) :
    ∀ {B : Body W A} {EB : List (List Step × List W × (List Step × ℕ × π))} {σ : ℕ → ℕ},
      BodyInsE K isDisc splitAt cutAt b0 E0 B EB σ →
      ∃ F Ed', B = .disc F .nil ∧ DiscInsE K isDisc splitAt cutAt Δ Ed F Ed' σ ∧ EB = prefG [Step.tens_l] Ed'
  | _, _, _, .refl _ _ => ⟨Δ, Ed, hb0, .refl _ _, hE0⟩
  | _, _, _, .cup n X k hprev hp hn hX => by
      obtain ⟨F, Ed', rfl, hF, rfl⟩ := BodyInsE.single hb0 hE0 hprev
      have hnF : n ≤ (F.front K).length := by simpa [Body.front] using hn
      have hpF : F.Placeable K n := by
        simp only [Body.Placeable] at hp
        rcases hp with ⟨-, h⟩ | ⟨h, -⟩
        · exact h
        · omega
      have hr : InsRouteB K (.disc F .nil) n [Step.tens_l] F n := .disc hnF .here
      refine ⟨F.insertCup K n X, insEL K isDisc splitAt cutAt F n X k Ed', ?_, .cup n X k hF hpF hnF hX, ?_⟩
      · simp [Body.insertCup, hnF]
      · simp only [bodyInsEL, insEL, prefG, List.map_cons]
        congr 1
        · simp [hr.insNew X]
        · rw [List.map_flatMap, List.flatMap_map]
          refine List.flatMap_congr fun e _ => ?_
          have := bodyInsEnt_route' (isDisc := isDisc) (splitAt := splitAt) (cutAt := cutAt) hr X e
          simpa [prefG] using this

end SymPlGH.Paper.Section14Composite

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter} {ext : ExtLetterEs}
  {Δr : Disc Letter (Section14Composite.Piece P)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐊" => plusKinds Cat r.program

/-- **A segment of the construction of a node whose parts are a disc alone is that disc**, at its place under
`[tens_l]` with the same map: where the construction entries of the node are its disc entries under `[tens_l]`. -/
theorem Record.hconv_discParts {i o : ℕ} {Δ : Disc Letter (Section14Composite.Piece P)}
    (hP : Record.partsAt' Cat leg cands K r i = discParts Δ)
    (hb : (Record.letterEs' Cat K r leg cands ext i o).2.1 =
      prefL [Step.tens_l] (Record.letterEs' Cat K r leg cands ext i o).1) :
    ∀ Pth Bimg Bpost σ E', Record.DLinkBody Cat K r leg cands ext Δr i o Pth Bimg Bpost σ E' →
      ∃ (F : Disc Letter (Section14Composite.Piece P)) (E'' : List LetterEntry), Bimg = .disc F .nil ∧
        Record.DLinkDisc Cat K r leg cands ext Δr i o (Pth ++ [Step.tens_l]) F σ E'' := by
  intro Pth Bimg Bpost σ E' hlink
  obtain ⟨b, hbd, ⟨Pd, q, lam, Bpre, hfam, rfl⟩, hh, hroot⟩ := hlink
  rw [hP] at hbd
  simp only [discParts, Option.some.injEq] at hbd
  subst hbd
  rw [hb] at hh
  obtain ⟨F, Ed', rfl, hF, rfl⟩ := BodyInsE.single rfl rfl hh
  refine ⟨F, Ed', rfl, Δ, by rw [hP]; rfl, ?_, hF, fun e he => ?_⟩
  · have hB := famDiscAtB_append_discT F Bpost Bpre
    have hBp : Bpre.append ((Body.disc F .nil).append Bpost) = Bpre.append (.disc F Bpost) := by
      simp [Body.append]
    rw [hBp] at hfam
    cases lam with
    | none =>
        have := FamDiscAt.trans' hfam (.body hB)
        simpa [List.append_assoc] using this
    | some l =>
        have := FamDiscAt.trans' hfam (.bodyL hB)
        simpa [List.append_assoc] using this
  · obtain ⟨e0, he0, k1, k2, k3⟩ := hroot ([Step.tens_l] ++ e.1, e.2) (List.mem_map.mpr ⟨e, he, rfl⟩)
    exact ⟨e0, he0, by rw [k1]; simp, k2, k3⟩

end SymPlGH.Paper.Section14Record
