module

public import SymPlGH.Paper.Section14PlusDiscFamilyInnerE
public import SymPlGH.Paper.Section14PlusDiscFamilyPairInner

/-!
# The discs of the children in the inner image of the disc of a node (Section 14.10, Lemma 14.47)

After the cups placed later, the disc of a node is its inner image with cups around it (`DiscInsE.inner`); the cups
placed inside the front of a construction (C1) go into its discs and legs. So the inner image of a construction of two
discs (a juxtaposition) is the construction of the two discs with their own histories (`DiscInnerE.two`), and that of a
construction with a local tensor in its port is the construction with the same local tensor and a history of its
discs and legs (`DiscInnerE.localS`), the entries of the parts under the paths of the parts.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Paper.Section14Record

variable {W A : Type} {K : Kinds W A} {π : Type} {isDisc : π → Bool}
  {splitAt : ℕ → π → Option (π × π)} {cutAt : ℕ → ℕ → π → Option (π × π)}

local notation "𝓔" => List (List Step × List W × (List Step × ℕ × π))

theorem EndWrap.famDiscAt {G F : Disc W A} {Wp : List Step} {s : ℕ → ℕ} (h : EndWrap K G F Wp s) :
    FamDiscAt F Wp G := by
  induction h with
  | refl => exact .self
  | left _ _ _ _ ih => exact .body (.discR (.disc ih))
  | right _ _ _ _ ih => exact .body (.disc ih)

/-- **Entries under a disc the cup misses** stay under it, at the moved path. -/
theorem InsMiss.under {G F : Disc W A} {n : ℕ} {X : List W} {p : List Step} {Ea E : 𝓔} (hm : InsMiss K G n X p F)
    (k : List Step × ℕ × π) (hu : ∀ e ∈ Ea, UnderE p e E) :
    ∀ e ∈ Ea, UnderE (Disc.insT K G n X p) e (insEL K isDisc splitAt cutAt G n X k E) := by
  intro e he
  obtain ⟨e0, he0, h1, h2, h3⟩ := hu e he
  have hE : insEnt K isDisc splitAt cutAt G n X e0 =
      [(Disc.insT K G n X p ++ (e.1 ++ e.2.2.1), e.2.1, ([], e.2.2.2))] := by
    rw [← insEnt_normE, normE_of_underE h1 h2 h3]
    simpa [normE] using insEnt_miss (isDisc := isDisc) (splitAt := splitAt) (cutAt := cutAt) hm (normE e)
  refine ⟨(Disc.insT K G n X p ++ (e.1 ++ e.2.2.1), e.2.1, ([], e.2.2.2)), ?_, by simp, rfl, rfl⟩
  simp only [insEL, List.mem_cons, List.mem_flatMap]
  exact Or.inr ⟨e0, he0, by rw [hE]; exact List.mem_singleton_self _⟩

/-! ## A construction of two discs -/

theorem front_two (q : List W) (a b : Disc W A) :
    ((Disc.local q none (.disc a (.disc b .nil))).front K).length = (a.front K).length + (b.front K).length := by
  simp [Disc.front, Body.front]

/-- **The inner image of a construction (C1) of two discs**: the construction of the two discs with their own
histories, the places of the front moved by the two maps side by side, the entries of each disc under its path. -/
theorem DiscInnerE.two {q : List W} {da db : Disc W A} {E Ea0 Eb0 : 𝓔}
    (hua : ∀ e ∈ Ea0, UnderE [Step.tens_l] e E) (hub : ∀ e ∈ Eb0, UnderE [Step.tens_r, Step.tens_l] e E) :
    ∀ {G : Disc W A} {EG : 𝓔} {τ : ℕ → ℕ},
      DiscInnerE K isDisc splitAt cutAt (.local q none (.disc da (.disc db .nil))) E G EG τ →
      ∃ Fa Fb τa τb Ea Eb, G = .local q none (.disc Fa (.disc Fb .nil)) ∧
        DiscInsE K isDisc splitAt cutAt da Ea0 Fa Ea τa ∧ DiscInsE K isDisc splitAt cutAt db Eb0 Fb Eb τb ∧
        (∀ j, τ j = tensorσ (da.front K).length (Fa.front K).length τa τb j) ∧
        (∀ e ∈ Ea, UnderE [Step.tens_l] e EG) ∧ (∀ e ∈ Eb, UnderE [Step.tens_r, Step.tens_l] e EG)
  | _, _, _, .refl _ _ =>
      ⟨da, db, id, id, Ea0, Eb0, rfl, .refl _ _, .refl _ _, fun j => by simp [tensorσ]; omega, hua, hub⟩
  | _, _, _, .cup n X k hi hp h0 hn hX => by
      obtain ⟨Fa, Fb, τa, τb, Ea, Eb, rfl, hA, hB, hτ, hEa, hEb⟩ := DiscInnerE.two hua hub hi
      have h1 : ¬ ((Disc.local q none (.disc Fa (.disc Fb .nil))).front K).length ≤ n := Nat.not_le.mpr hn
      rw [front_two] at hn
      have hpb : Body.Placeable K (.disc Fa (.disc Fb .nil)) n := by
        simp only [Disc.Placeable] at hp
        rcases hp with h | h | h
        · exact absurd h h0
        · exact absurd h h1
        · exact h
      simp only [Body.Placeable] at hpb
      by_cases hle : n ≤ (Fa.front K).length
      · have hpa : Fa.Placeable K n := by
          rcases hpb with ⟨-, h⟩ | ⟨h, -⟩
          · exact h
          · omega
        have hr : InsRoute K (.local q none (.disc Fa (.disc Fb .nil))) n [Step.tens_l] Fa n :=
          .localN h0 h1 (.disc hle .here)
        have hmiss : InsMiss K (.local q none (.disc Fa (.disc Fb .nil))) n X [Step.tens_r, Step.tens_l] Fb := by
          rcases (FamDiscAt.body (p := q) (.discR (d := Fa) (.disc (r := .nil) (.self (d := Fb))))).route_or_miss
              (K := K) n X with ⟨m, hr'⟩ | hm
          · cases hr' with
            | localN _ _ hb => cases hb with
              | discR hc _ => exact absurd hle hc
          · exact hm
        have hT : Disc.insT K (.local q none (.disc Fa (.disc Fb .nil))) n X [Step.tens_r, Step.tens_l] =
            [Step.tens_r, Step.tens_l] := by simp [Disc.insT, Body.insT, h0, h1, hle]
        refine ⟨Fa.insertCup K n X, Fb, insShift n (2 * X.length) ∘ τa, τb,
          insEL K isDisc splitAt cutAt Fa n X k Ea, Eb, ?_, .cup n X k hA hpa hle hX, hB, ?_,
          hr.under X k hEa, ?_⟩
        · simp [Disc.insertCup, Body.insertCup, h0, h1, hle]
        · intro j
          rw [Function.comp_apply, hτ j, len_front_insertCup Fa n X hpa hle]
          unfold tensorσ
          split
          · rfl
          · simp only [insShift]; split_ifs <;> omega
        · have := hmiss.under (isDisc := isDisc) (splitAt := splitAt) (cutAt := cutAt) k hEb
          rwa [hT] at this
      · have hlt : (Fa.front K).length < n := Nat.lt_of_not_le hle
        have hle' : n - (Fa.front K).length ≤ (Fb.front K).length := by omega
        have hpb' : Fb.Placeable K (n - (Fa.front K).length) := by
          rcases hpb with ⟨h, -⟩ | ⟨-, h⟩
          · omega
          · rcases h with ⟨-, h⟩ | ⟨h, -⟩
            · exact h
            · omega
        have hr : InsRoute K (.local q none (.disc Fa (.disc Fb .nil))) n [Step.tens_r, Step.tens_l] Fb
            (n - (Fa.front K).length) := .localN h0 h1 (.discR hle (.disc hle' .here))
        have hmiss : InsMiss K (.local q none (.disc Fa (.disc Fb .nil))) n X [Step.tens_l] Fa := by
          rcases (FamDiscAt.body (p := q) (.disc (r := .disc Fb .nil) (.self (d := Fa)))).route_or_miss
              (K := K) n X with ⟨m, hr'⟩ | hm
          · cases hr' with
            | localN _ _ hb => cases hb with
              | disc hc _ => exact absurd hc hle
          · exact hm
        have hT : Disc.insT K (.local q none (.disc Fa (.disc Fb .nil))) n X [Step.tens_l] = [Step.tens_l] := by
          simp [Disc.insT, Body.insT, h0, h1, hle]
        refine ⟨Fa, Fb.insertCup K (n - (Fa.front K).length) X, τa,
          insShift (n - (Fa.front K).length) (2 * X.length) ∘ τb, Ea,
          insEL K isDisc splitAt cutAt Fb (n - (Fa.front K).length) X k Eb, ?_, hA,
          .cup _ X k hB hpb' hle' hX, ?_, ?_, hr.under X k hEb⟩
        · simp [Disc.insertCup, Body.insertCup, h0, h1, hle, hle']
        · intro j
          rw [Function.comp_apply, hτ j]
          unfold tensorσ
          split
          · rename_i hj
            have hs := (hA.toAt.slot hj).1
            simp only [insShift]; split_ifs <;> omega
          · simp only [Function.comp_apply, insShift]; split_ifs <;> omega
        · have := hmiss.under (isDisc := isDisc) (splitAt := splitAt) (cutAt := cutAt) k hEa
          rwa [hT] at this

/-! ## A construction with a local tensor in its port -/

theorem bodyInsEnt_normE (b : Body W A) (n : ℕ) (X : List W) (e : List Step × List W × (List Step × ℕ × π)) :
    bodyInsEnt K isDisc splitAt cutAt b n X (normE e) = bodyInsEnt K isDisc splitAt cutAt b n X e := by
  simp [bodyInsEnt, normE]

theorem insEnt_localS_body {q : List W} {l : Term W A} {B : Body W A} {n : ℕ} (X : List W)
    (h0 : n ≠ 0) (h1 : ¬ (Disc.front K (.local q (some l) B)).length ≤ n) (Q : List Step) (w : List W)
    (κ : ℕ × π) :
    insEnt K isDisc splitAt cutAt (.local q (some l) B) n X (Step.compR :: Q, w, ([], κ)) =
      prefG [Step.compR] (bodyInsEnt K isDisc splitAt cutAt B n X (Q, w, ([], κ))) := by
  unfold insEnt bodyInsEnt
  simp only [List.append_nil, List.cons_append, List.nil_append, Disc.insT, Disc.insId, Disc.insCut, h0, h1,
    ite_false]
  split_ifs
  · rcases (Body.insCut K B n X Q).bind (fun k => cutAt k X.length κ.2) with _ | pr <;> simp [prefG]
  · rcases hs : Body.insId K B n X Q with _ | s
    · simp [prefG]
    · rcases hp : splitAt s.2.2 κ.2 with _ | pr <;> simp [preSplit, hp, prefG]

theorem insEnt_localS_lam {q : List W} {l : Term W A} {B : Body W A} {n : ℕ} (X : List W)
    (h0 : n ≠ 0) (h1 : ¬ (Disc.front K (.local q (some l) B)).length ≤ n) (Q : List Step) (w : List W)
    (κ : ℕ × π) :
    insEnt K isDisc splitAt cutAt (.local q (some l) B) n X (Step.compL :: Q, w, ([], κ)) =
      [(Step.compL :: Q, w, ([], κ))] := by
  unfold insEnt
  simp only [List.append_nil, Disc.insT, Disc.insId, Disc.insCut, h0, h1, ite_false, Option.bind_none]
  split_ifs <;> rfl

/-- **The inner image of a construction (C1) with a local tensor in its port**: the same local tensor, its discs and
legs with a history of their own (the same map of places), the entries of the construction under `[compR]` and those
inside the local tensor under `[compL]` at their places. -/
theorem DiscInnerE.localS {q : List W} {l : Term W A} {b : Body W A} {E Eb0 El0 : 𝓔}
    (hub : ∀ e ∈ Eb0, UnderE [Step.compR] e E) (hul : ∀ e ∈ El0, UnderE [Step.compL] e E) :
    ∀ {G : Disc W A} {EG : 𝓔} {τ : ℕ → ℕ},
      DiscInnerE K isDisc splitAt cutAt (.local q (some l) b) E G EG τ →
      ∃ B Eb, G = .local q (some l) B ∧ BodyInsE K isDisc splitAt cutAt b Eb0 B Eb τ ∧
        (∀ e ∈ Eb, UnderE [Step.compR] e EG) ∧ (∀ e ∈ El0, UnderE [Step.compL] e EG)
  | _, _, _, .refl _ _ => ⟨b, Eb0, rfl, .refl _ _, hub, hul⟩
  | _, _, _, .cup n X k hi hp h0 hn hX => by
      obtain ⟨B, Eb, rfl, hB, hEb, hEl⟩ := DiscInnerE.localS hub hul hi
      have h1 : ¬ ((Disc.local q (some l) B).front K).length ≤ n := Nat.not_le.mpr hn
      have hpB : B.Placeable K n := by
        simp only [Disc.Placeable] at hp
        rcases hp with h | h | h
        · exact absurd h h0
        · exact absurd h h1
        · exact h
      have hnB : n ≤ (B.front K).length := by simp [Disc.front] at hn; omega
      refine ⟨B.insertCup K n X, bodyInsEL K isDisc splitAt cutAt B n X k Eb, ?_, .cup n X k hB hpB hnB hX, ?_, ?_⟩
      · simp [Disc.insertCup, h0, h1]
      · intro e he
        simp only [bodyInsEL, List.mem_cons, List.mem_flatMap] at he
        rcases he with rfl | ⟨e1, he1, he⟩
        · refine ⟨((Disc.local q (some l) B).insNew K n X, X, k), List.mem_cons_self, ?_, rfl, rfl⟩
          simp [Disc.insNew, h0, h1]
        · obtain ⟨e0, he0, k1, k2, k3⟩ := hEb e1 he1
          have hn0 : normE e0 = (Step.compR :: (e1.1 ++ e1.2.2.1), e1.2.1, ([], e1.2.2.2)) := by
            simp only [normE, k1, k2, k3, List.cons_append, List.nil_append]
          have hE : insEnt K isDisc splitAt cutAt (.local q (some l) B) n X e0 =
              prefG [Step.compR] (bodyInsEnt K isDisc splitAt cutAt B n X e1) := by
            rw [← insEnt_normE, hn0, insEnt_localS_body X h0 h1]
            have := bodyInsEnt_normE (K := K) (isDisc := isDisc) (splitAt := splitAt) (cutAt := cutAt) B n X e1
            simp only [normE] at this
            rw [this]
          refine ⟨([Step.compR] ++ e.1, e.2), ?_, by simp, rfl, rfl⟩
          simp only [insEL, List.mem_cons, List.mem_flatMap]
          exact Or.inr ⟨e0, he0, by rw [hE]; exact List.mem_map.mpr ⟨e, he, rfl⟩⟩
      · intro e he
        obtain ⟨e0, he0, k1, k2, k3⟩ := hEl e he
        have hn0 : normE e0 = (Step.compL :: (e.1 ++ e.2.2.1), e.2.1, ([], e.2.2.2)) := by
          simp only [normE, k1, k2, k3, List.cons_append, List.nil_append]
        have hE : insEnt K isDisc splitAt cutAt (.local q (some l) B) n X e0 =
            [(Step.compL :: (e.1 ++ e.2.2.1), e.2.1, ([], e.2.2.2))] := by
          rw [← insEnt_normE, hn0, insEnt_localS_lam X h0 h1]
        refine ⟨(Step.compL :: (e.1 ++ e.2.2.1), e.2.1, ([], e.2.2.2)), ?_, by simp, rfl, rfl⟩
        simp only [insEL, List.mem_cons, List.mem_flatMap]
        exact Or.inr ⟨e0, he0, by rw [hE]; exact List.mem_singleton_self _⟩

/-! ## Sublists, parts kept by every cup, blocks -/

/-- **A history carries any sublist of its entries**, with the same discs and map. -/
theorem DiscInsE.sub {d : Disc W A} {E : 𝓔} {E0 : 𝓔} (h0 : ∀ e ∈ E0, e ∈ E) :
    ∀ {F : Disc W A} {E' : 𝓔} {σ : ℕ → ℕ}, DiscInsE K isDisc splitAt cutAt d E F E' σ →
      ∃ E0', DiscInsE K isDisc splitAt cutAt d E0 F E0' σ ∧ ∀ e ∈ E0', e ∈ E'
  | _, _, _, .refl _ _ => ⟨E0, .refl _ _, h0⟩
  | _, _, _, .cup n X k hprev hp hn hX => by
      obtain ⟨E1, h1, hs⟩ := DiscInsE.sub h0 hprev
      refine ⟨insEL K isDisc splitAt cutAt _ n X k E1, .cup n X k h1 hp hn hX, fun e he => ?_⟩
      simp only [insEL, List.mem_cons, List.mem_flatMap] at he ⊢
      rcases he with rfl | ⟨e1, he1, he⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨e1, hs e1 he1, he⟩

mutual
/-- A part kept by every cup in a disc of the family is kept in the outer disc, under the path. -/
theorem FamDiscAt.keptAt : ∀ {G : Disc W A} {p : List Step} {F : Disc W A}, FamDiscAt G p F →
    ∀ {q : List Step} {u : Term W A}, KeptAt K F q u → KeptAt K G (p ++ q) u
  | _, _, _, .self, _, _, h => h
  | _, _, _, .body h, _, _, h' => .body (FamDiscAtB.keptAt h h')
  | _, _, _, .bodyL h, _, _, h' => .bodyL (FamDiscAtB.keptAt h h')
  | _, _, _, .wrap h, _, _, h' => .wrap (FamDiscAt.keptAt h h')
  | _, _, _, .pairing h, _, _, h' => .pairing (FamDiscAt.keptAt h h')
  | _, _, _, .bendFront h, _, _, h' => .bendFront (FamDiscAt.keptAt h h')

theorem FamDiscAtB.keptAt : ∀ {b : Body W A} {p : List Step} {F : Disc W A}, FamDiscAtB b p F →
    ∀ {q : List Step} {u : Term W A}, KeptAt K F q u → KeptAtB K b (p ++ q) u
  | _, _, _, .disc h, _, _, h' => .disc (FamDiscAt.keptAt h h')
  | _, _, _, .discR h, _, _, h' => .discR (FamDiscAtB.keptAt h h')
  | _, _, _, .legR h, _, _, h' => .legR (FamDiscAtB.keptAt h h')
end

theorem Body.append_nil_exact : ∀ b : Body W A, b.append .nil = b
  | .nil => rfl
  | .disc d r => by simp [Body.append, Body.append_nil_exact r]
  | .leg w r => by simp [Body.append, Body.append_nil_exact r]

theorem insShift_comp_mid (n a w₁ w₂ : ℕ) (ha : a ≤ w₁) :
    insShift (n + a) w₂ ∘ insShift n w₁ = insShift n (w₁ + w₂) := by
  funext j
  simp only [Function.comp_apply, insShift]
  split_ifs <;> omega

/-- **The cups of the blocks of a string, each at the midpoint of the cup before**, extend a history by one map of the
places: all the letters of the blocks and their duals at the position. -/
theorem DiscInsE.insCupsShift {d0 : Disc W A} {E0 : 𝓔} :
    ∀ (Xs : List (List W)) {d : Disc W A} {n : ℕ} (kf : ℕ → List Step × ℕ × π) {Ea : 𝓔} {σ : ℕ → ℕ},
      DiscInsE K isDisc splitAt cutAt d0 E0 d Ea σ → d.Valid K → d.Placeable K n → n ≤ (Disc.front K d).length →
      (∀ X ∈ Xs, ∀ w ∈ X, ¬ K.colour w) →
      DiscInsE K isDisc splitAt cutAt d0 E0 (d.insertCups K n Xs) (insCupsEL K isDisc splitAt cutAt d n Xs kf Ea)
        (insShift n (2 * Xs.flatten.length) ∘ σ)
  | [], d, n, kf, Ea, σ, h, _, _, _, _ => by
      have : insShift n (2 * ([] : List (List W)).flatten.length) ∘ σ = σ := by
        funext j; simp [insShift]
      rw [this]; exact h
  | X :: Xs, d, n, kf, Ea, σ, h, hv, hp, hn, hX => by
      obtain ⟨hp', hn'⟩ := Disc.placeable_mid d n X hv hn hp
      simp only [Disc.insertCups, insCupsEL]
      have ih := DiscInsE.insCupsShift Xs (fun j => kf (j + 1)) (.cup n X (kf 0) h hp hn (hX X List.mem_cons_self))
        (Disc.valid_insertCup d n X (hX X List.mem_cons_self) hv hp) hp' hn'
        (fun Y hY => hX Y (List.mem_cons_of_mem _ hY))
      have he : insShift (n + X.length) (2 * Xs.flatten.length) ∘ (insShift n (2 * X.length) ∘ σ) =
          insShift n (2 * (X :: Xs).flatten.length) ∘ σ := by
        rw [← Function.comp_assoc, insShift_comp_mid n X.length (2 * X.length) _ (by omega)]
        simp [List.flatten_cons, List.length_append]; ring_nf
      rw [he] at ih
      exact ih

end SymPlGH.Paper.Section14Composite

/-! ## The children of the nodes, in the inner image -/

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter} {ext : ExtLetterEs}
  {Δr : Disc Letter (Section14Composite.Piece P)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐊" => plusKinds Cat r.program
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1

/-- **The entries of the local tensor in its port of a node are at the position `[]`.** -/
theorem Record.letterEs'_port_nil : ∀ i o, ∀ e ∈ (Record.letterEs' Cat K r leg cands ext i o).2.2, e.1 = [] := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro o e he
  rw [Record.letterEs'] at he
  by_cases hi : i < r.exprs.length
  swap
  · simp [hi] at he
  rw [dite_eq_left_of_eq_true (eq_true hi)] at he
  cases heq : r.exprs[i] with
  | fixed t s g => simp only [heq, partL, List.mem_singleton] at he; subst he; rfl
  | fixedMap t s g => simp only [heq, partL, List.mem_singleton] at he; subst he; rfl
  | cup p => simp only [heq, partL, List.mem_singleton] at he; subst he; rfl
  | ident p => simp only [heq, partL, List.mem_singleton] at he; subst he; rfl
  | mtensor a b =>
      simp only [heq, innerL, List.mem_append, List.mem_map] at he
      rcases he with ⟨e0, he0, rfl⟩ | ⟨e0, he0, rfl⟩
      · by_cases ha : a < i
        · simp only [ha, dite_true] at he0; exact ih a ha _ e0 he0
        · simp [ha] at he0
      · by_cases hb : b < i
        · simp only [hb, dite_true] at he0; exact ih b hb _ e0 he0
        · simp [hb] at he0
  | placeCup p a n =>
      simp only [heq] at he
      split at he
      · simp only [partL, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl <;> rfl
      · simp at he
  | scalar c a =>
      by_cases ha : a < i
      · simp only [heq, ha, dite_true] at he; exact ih a ha _ e he
      · simp [heq, ha] at he
  | bend a k =>
      simp only [heq] at he
      split at he <;> simp at he
  | _ => simp [heq] at he

theorem underE_trans3 {p q s : List Step} {e : LetterEntry} {E1 E2 E3 : List LetterEntry}
    (h1 : Section14Composite.UnderE q e E1) (h2 : ∀ e' ∈ E1, Section14Composite.UnderE s e' E2)
    (h3 : ∀ e' ∈ E2, Section14Composite.UnderE p e' E3) : Section14Composite.UnderE (p ++ s ++ q) e E3 := by
  have := UnderE.trans (UnderE.trans h1 h2) h3
  simpa [List.append_assoc] using this

/-- **The children of a juxtaposition, in the inner image of the disc of the node**: the inner image is the construction
of the discs of the children with their own histories at their places in the disc of the root, the map of the places
of the node being the two maps side by side through the cups around. -/
theorem Record.dLink_child_juxt_exact {i o a b : ℕ} (he : r.exprs[i]? = some (.juxt a b)) {Pth : List Step}
    {F : Disc Letter (Section14Composite.Piece P)} {σ : ℕ → ℕ} {E' : List LetterEntry}
    (hlink : Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E') :
    ∃ (da db G : Disc Letter (Section14Composite.Piece P)) (Wp : List Step) (s σG : ℕ → ℕ)
      (Fa Fb : Disc Letter (Section14Composite.Piece P)) (τa τb : ℕ → ℕ) (Ea Eb : List LetterEntry),
      (Record.partsAt' Cat leg cands K r a).disc = some da ∧ (Record.partsAt' Cat leg cands K r b).disc = some db ∧
      EndWrap (𝐊) G F Wp s ∧ G = .local (da.port ++ (db.port ++ [])) none (.disc Fa (.disc Fb .nil)) ∧
      (∀ j < (da.front (𝐊)).length + (db.front (𝐊)).length, σ j = s (σG j)) ∧
      (∀ j, σG j = tensorσ (da.front (𝐊)).length (Fa.front (𝐊)).length τa τb j) ∧
      (∀ j < (da.front (𝐊)).length + (db.front (𝐊)).length, σG j < (G.front (𝐊)).length) ∧
      Record.DLinkDisc Cat K r leg cands ext Δr a (Record.childOff Cat K r i [Step.tens_l] o)
        (Pth ++ Wp ++ [Step.tens_l]) Fa τa Ea ∧
      Record.DLinkDisc Cat K r leg cands ext Δr b (Record.childOff Cat K r i [Step.tens_r] o)
        (Pth ++ Wp ++ [Step.tens_r, Step.tens_l]) Fb τb Eb := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨Δi, hΔi, hF, hh, hroot⟩ := hlink
  have hP := partsAt'_eq_env Cat leg cands K r i hi
  rw [he', nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)] at hP
  rw [hP] at hΔi
  simp only [nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔi
  obtain ⟨da, hda, db, hdb, hΔ⟩ := hΔi
  obtain ⟨ha, hda'⟩ := envParts'_disc Cat leg cands K r hda
  obtain ⟨hb, hdb'⟩ := envParts'_disc Cat leg cands K r hdb
  subst hΔ
  have hL : (Record.letterEs' Cat K r leg cands ext i o).1 =
      prefL [Step.tens_l] (Record.letterEs' Cat K r leg cands ext a (Record.childOff Cat K r i [Step.tens_l] o)).1 ++
        prefL [Step.tens_r, Step.tens_l]
          (Record.letterEs' Cat K r leg cands ext b (Record.childOff Cat K r i [Step.tens_r] o)).1 := by
    rw [Record.letterEs', dite_eq_left_of_eq_true (eq_true hi)]
    simp [he', ha, hb]
  obtain ⟨G, EG, Wp, s, τ, hw, hin, hσ, hEG⟩ := DiscInsE.inner hh
  obtain ⟨Fa, Fb, τa, τb, Ea, Eb, rfl, hA, hB, hτ, hEa, hEb⟩ := DiscInnerE.two
    (Ea0 := (Record.letterEs' Cat K r leg cands ext a (Record.childOff Cat K r i [Step.tens_l] o)).1)
    (Eb0 := (Record.letterEs' Cat K r leg cands ext b (Record.childOff Cat K r i [Step.tens_r] o)).1)
    (fun e he => by rw [hL]; exact underE_pref (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩)))
    (fun e he => by rw [hL]; exact underE_pref (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩))) hin
  have hfr : ((Disc.local (da.port ++ (db.port ++ [])) none (.disc da (.disc db .nil))).front (𝐊)).length =
      (da.front (𝐊)).length + (db.front (𝐊)).length := front_two _ _ _
  refine ⟨da, db, _, Wp, s, τ, Fa, Fb, τa, τb, Ea, Eb, hda', hdb', hw, rfl, fun j hj => hσ j (by rw [hfr]; exact hj), hτ,
    fun j hj => (hin.toE.toAt.slot (by rw [hfr]; exact hj)).1, ⟨da, hda', ?_, hA, fun e he => ?_⟩,
    ⟨db, hdb', ?_, hB, fun e he => ?_⟩⟩
  · have := FamDiscAt.trans' (FamDiscAt.trans' hF hw.famDiscAt) (.body (.disc (.self (d := Fa))))
    simpa [List.append_assoc] using this
  · exact underE_trans3 (hEa e he) hEG hroot
  · have := FamDiscAt.trans' (FamDiscAt.trans' hF hw.famDiscAt) (.body (.discR (.disc (.self (d := Fb)))))
    simpa [List.append_assoc] using this
  · exact underE_trans3 (hEb e he) hEG hroot

/-- **The children of a tensor of maps, in the inner image of the disc of the node**: the inner image is the construction
of the discs of the children with their own histories at their places in the disc of the root, the map of the places
of the node being the two maps side by side through the cups around. -/
theorem Record.dLink_child_mtensor_exact {i o a b : ℕ} (he : r.exprs[i]? = some (.mtensor a b)) {Pth : List Step}
    {F : Disc Letter (Section14Composite.Piece P)} {σ : ℕ → ℕ} {E' : List LetterEntry}
    (hlink : Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E') :
    ∃ (da db G : Disc Letter (Section14Composite.Piece P)) (Wp : List Step) (s σG : ℕ → ℕ)
      (Fa Fb : Disc Letter (Section14Composite.Piece P)) (τa τb : ℕ → ℕ) (Ea Eb : List LetterEntry),
      (Record.partsAt' Cat leg cands K r a).disc = some da ∧ (Record.partsAt' Cat leg cands K r b).disc = some db ∧
      EndWrap (𝐊) G F Wp s ∧ G = .local (da.port ++ (db.port ++ [])) none (.disc Fa (.disc Fb .nil)) ∧
      (∀ j < (da.front (𝐊)).length + (db.front (𝐊)).length, σ j = s (σG j)) ∧
      (∀ j, σG j = tensorσ (da.front (𝐊)).length (Fa.front (𝐊)).length τa τb j) ∧
      (∀ j < (da.front (𝐊)).length + (db.front (𝐊)).length, σG j < (G.front (𝐊)).length) ∧
      Record.DLinkDisc Cat K r leg cands ext Δr a (Record.childOff Cat K r i [Step.tens_l] o)
        (Pth ++ Wp ++ [Step.tens_l]) Fa τa Ea ∧
      Record.DLinkDisc Cat K r leg cands ext Δr b (Record.childOff Cat K r i [Step.tens_r] o)
        (Pth ++ Wp ++ [Step.tens_r, Step.tens_l]) Fb τb Eb := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨Δi, hΔi, hF, hh, hroot⟩ := hlink
  have hP := partsAt'_eq_env Cat leg cands K r i hi
  rw [he', nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)] at hP
  rw [hP] at hΔi
  simp only [nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔi
  obtain ⟨da, hda, db, hdb, hΔ⟩ := hΔi
  obtain ⟨ha, hda'⟩ := envParts'_disc Cat leg cands K r hda
  obtain ⟨hb, hdb'⟩ := envParts'_disc Cat leg cands K r hdb
  subst hΔ
  have hL : (Record.letterEs' Cat K r leg cands ext i o).1 =
      prefL [Step.tens_l] (Record.letterEs' Cat K r leg cands ext a (Record.childOff Cat K r i [Step.tens_l] o)).1 ++
        prefL [Step.tens_r, Step.tens_l]
          (Record.letterEs' Cat K r leg cands ext b (Record.childOff Cat K r i [Step.tens_r] o)).1 := by
    rw [Record.letterEs', dite_eq_left_of_eq_true (eq_true hi)]
    simp [he', ha, hb]
  obtain ⟨G, EG, Wp, s, τ, hw, hin, hσ, hEG⟩ := DiscInsE.inner hh
  obtain ⟨Fa, Fb, τa, τb, Ea, Eb, rfl, hA, hB, hτ, hEa, hEb⟩ := DiscInnerE.two
    (Ea0 := (Record.letterEs' Cat K r leg cands ext a (Record.childOff Cat K r i [Step.tens_l] o)).1)
    (Eb0 := (Record.letterEs' Cat K r leg cands ext b (Record.childOff Cat K r i [Step.tens_r] o)).1)
    (fun e he => by rw [hL]; exact underE_pref (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩)))
    (fun e he => by rw [hL]; exact underE_pref (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩))) hin
  have hfr : ((Disc.local (da.port ++ (db.port ++ [])) none (.disc da (.disc db .nil))).front (𝐊)).length =
      (da.front (𝐊)).length + (db.front (𝐊)).length := front_two _ _ _
  refine ⟨da, db, _, Wp, s, τ, Fa, Fb, τa, τb, Ea, Eb, hda', hdb', hw, rfl, fun j hj => hσ j (by rw [hfr]; exact hj), hτ,
    fun j hj => (hin.toE.toAt.slot (by rw [hfr]; exact hj)).1, ⟨da, hda', ?_, hA, fun e he => ?_⟩,
    ⟨db, hdb', ?_, hB, fun e he => ?_⟩⟩
  · have := FamDiscAt.trans' (FamDiscAt.trans' hF hw.famDiscAt) (.body (.disc (.self (d := Fa))))
    simpa [List.append_assoc] using this
  · exact underE_trans3 (hEa e he) hEG hroot
  · have := FamDiscAt.trans' (FamDiscAt.trans' hF hw.famDiscAt) (.body (.discR (.disc (.self (d := Fb)))))
    simpa [List.append_assoc] using this
  · exact underE_trans3 (hEb e he) hEG hroot

/-- **The children of a composite of two nodes (`compParts`), in the inner image of the disc of the node**: the inner
image is the construction with the local tensor in its port of the first child and the discs and legs of the second with
their history, the local tensor at its place and the construction as a segment at its place in the disc of the root. -/
theorem Record.dLink_comp_exact {i o x y ox oy : ℕ} {l : Term Letter (Section14Composite.Piece P)}
    {b : Body Letter (Section14Composite.Piece P)}
    (hl : (Record.partsAt' Cat leg cands K r x).port = some l) (hb : (Record.partsAt' Cat leg cands K r y).body = some b)
    (hΔ : (Record.partsAt' Cat leg cands K r i).disc = some (.local (l.src (𝐊)) (some l) b))
    (hL : (Record.letterEs' Cat K r leg cands ext i o).1 =
      innerL [Step.compL] (Record.letterEs' Cat K r leg cands ext x ox).2.2 ++
        prefL [Step.compR] (Record.letterEs' Cat K r leg cands ext y oy).2.1)
    {Pth : List Step} {F : Disc Letter (Section14Composite.Piece P)} {σ : ℕ → ℕ} {E' : List LetterEntry}
    (hlink : Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E') :
    ∃ (G : Disc Letter (Section14Composite.Piece P)) (Wp : List Step) (s σG : ℕ → ℕ)
      (B : Body Letter (Section14Composite.Piece P)) (Eb : List LetterEntry),
      EndWrap (𝐊) G F Wp s ∧ G = .local (l.src (𝐊)) (some l) B ∧
      (∀ j < (b.front (𝐊)).length, σ j = s (σG j)) ∧ (∀ j < (b.front (𝐊)).length, σG j < (G.front (𝐊)).length) ∧
      BodyInsAt (𝐊) b B σG ∧
      Record.DLinkPort Cat K r leg cands ext Δr x ox (Pth ++ Wp ++ [Step.compL]) l ∧
      Record.DLinkBody Cat K r leg cands ext Δr y oy (Pth ++ Wp ++ [Step.compR]) B .nil σG Eb := by
  obtain ⟨Δi, hΔi, hF, hh, hroot⟩ := hlink
  rw [hΔ, Option.some.injEq] at hΔi; subst hΔi
  obtain ⟨G, EG, Wp, s, τ, hw, hin, hσ, hEG⟩ := DiscInsE.inner hh
  obtain ⟨B, Eb, rfl, hB, hEb, hEl⟩ := DiscInnerE.localS
    (Eb0 := (Record.letterEs' Cat K r leg cands ext y oy).2.1)
    (El0 := (Record.letterEs' Cat K r leg cands ext x ox).2.2)
    (fun e he => by rw [hL]; exact underE_pref (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩)))
    (fun e he => by
      rw [hL]
      refine ⟨(e.1, e.2.1, (Step.compL :: e.2.2.1, e.2.2.2)),
        List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩), ?_, rfl, rfl⟩
      rw [Record.letterEs'_port_nil x ox e he]; rfl) hin
  have hfr : ((Disc.local (l.src (𝐊)) (some l) b).front (𝐊)).length = (b.front (𝐊)).length := by
    simp [Disc.front]
  have hFG := FamDiscAt.trans' hF hw.famDiscAt
  refine ⟨_, Wp, s, τ, B, Eb, hw, rfl, fun j hj => hσ j (by rw [hfr]; exact hj),
    fun j hj => (hin.toE.toAt.slot (by rw [hfr]; exact hj)).1, hB.toAt, ⟨hl, ?_, fun e he => ?_⟩,
    ⟨b, hb, ⟨Pth ++ Wp, l.src (𝐊), some l, .nil, ?_, by simp [Body.items, tensRs]⟩, hB, fun e he => ?_⟩⟩
  · have := FamDiscAt.keptAt hFG (KeptAt.lam (K := 𝐊) (p := l.src (𝐊)) (b := B) (P := []) (u := l) (by simp [Term.sub]))
    simpa [List.append_assoc] using this
  · exact underE_trans3 (hEl e he) hEG hroot
  · simpa [Body.append, Body.append_nil_exact] using hFG
  · exact underE_trans3 (hEb e he) hEG hroot

/-- **The children of an application of a map** (`compParts`), in the inner image of the disc of the node. -/
theorem Record.dLink_child_apply_exact {i o m a : ℕ} (he : r.exprs[i]? = some (.apply m a)) {Pth : List Step}
    {F : Disc Letter (Section14Composite.Piece P)} {σ : ℕ → ℕ} {E' : List LetterEntry}
    (hlink : Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E') :
    ∃ (l : Term Letter (Section14Composite.Piece P)) (b : Body Letter (Section14Composite.Piece P))
      (G : Disc Letter (Section14Composite.Piece P)) (Wp : List Step) (s σG : ℕ → ℕ)
      (B : Body Letter (Section14Composite.Piece P)) (Eb : List LetterEntry),
      (Record.partsAt' Cat leg cands K r a).port = some l ∧ (Record.partsAt' Cat leg cands K r m).body = some b ∧
      EndWrap (𝐊) G F Wp s ∧ G = .local (l.src (𝐊)) (some l) B ∧
      (∀ j < (b.front (𝐊)).length, σ j = s (σG j)) ∧ (∀ j < (b.front (𝐊)).length, σG j < (G.front (𝐊)).length) ∧
      BodyInsAt (𝐊) b B σG ∧
      Record.DLinkPort Cat K r leg cands ext Δr a (Record.childOff Cat K r i [Step.compL] o)
        (Pth ++ Wp ++ [Step.compL]) l ∧
      Record.DLinkBody Cat K r leg cands ext Δr m (Record.childOff Cat K r i [Step.compR] o)
        (Pth ++ Wp ++ [Step.compR]) B .nil σG Eb := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨Δi, hΔi, -⟩ := id hlink
  have hP := partsAt'_eq_env Cat leg cands K r i hi
  rw [he', nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)] at hP
  have hΔi' := hΔi
  rw [hP] at hΔi'
  simp only [nodeParts, compParts] at hΔi'
  rcases hl : (Record.envParts' Cat leg cands K r i a).port with _ | l <;>
    rcases hb : (Record.envParts' Cat leg cands K r i m).body with _ | b <;>
    simp only [hl, hb, reduceCtorEq] at hΔi'
  split_ifs at hΔi' with hat
  · simp only [discParts, Option.some.injEq] at hΔi'
    have ha : a < i := by
      by_contra h; simp [Record.envParts', h] at hl
    have hm : m < i := by
      by_contra h; simp [Record.envParts', h] at hb
    have hl' : (Record.partsAt' Cat leg cands K r a).port = some l := by simpa [Record.envParts', ha] using hl
    have hb' : (Record.partsAt' Cat leg cands K r m).body = some b := by simpa [Record.envParts', hm] using hb
    subst hΔi'
    have hL : (Record.letterEs' Cat K r leg cands ext i o).1 =
        innerL [Step.compL] (Record.letterEs' Cat K r leg cands ext a (Record.childOff Cat K r i [Step.compL] o)).2.2 ++
          prefL [Step.compR] (Record.letterEs' Cat K r leg cands ext m (Record.childOff Cat K r i [Step.compR] o)).2.1 := by
      rw [Record.letterEs', dite_eq_left_of_eq_true (eq_true hi)]
      simp [he', ha, hm]
    obtain ⟨G, Wp, s, σG, B, Eb, h1, h2, h3, h4, h5, h6, h7⟩ := Record.dLink_comp_exact hl' hb' hΔi hL hlink
    exact ⟨l, b, G, Wp, s, σG, B, Eb, hl', hb', h1, h2, h3, h4, h5, h6, h7⟩

/-- **The child of a cup placed in a front, in the disc of the node**: the disc of the child with the cups of the blocks
and the cups placed later is the disc of the node, the map of its places the map of the node after the shift of the
cups of the blocks; where the disc of the child is valid and the cups go at an allowed place of its front. -/
theorem Record.dLink_child_placeCup_exact {i o p a n : ℕ} (he : r.exprs[i]? = some (.placeCup p a n))
    {Pth : List Step} {F : Disc Letter (Section14Composite.Piece P)} {σ : ℕ → ℕ} {E' : List LetterEntry}
    (hlink : Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E')
    (hpl : ∀ c da, (r.exprLegs K a).bind (fun la => splitItems r.program n la.2) = some c →
      (Record.partsAt' Cat leg cands K r a).disc = some da →
      da.Valid (𝐊) ∧ da.Placeable (𝐊) (discLetters Cat r.program c.1).length ∧
        (discLetters Cat r.program c.1).length ≤ (Disc.front (𝐊) da).length ∧
        ∀ X ∈ cupBlocks Cat r.program p (Record.gapPlan Cat K r), ∀ w ∈ X, ¬ (𝐊).colour w) :
    ∃ (c : List Item × List Item) (da : Disc Letter (Section14Composite.Piece P)) (Ea : List LetterEntry),
      (r.exprLegs K a).bind (fun la => splitItems r.program n la.2) = some c ∧
      (Record.partsAt' Cat leg cands K r a).disc = some da ∧
      Record.DLinkDisc Cat K r leg cands ext Δr a (Record.childOff Cat K r i [Step.compL] o) Pth F
        (σ ∘ insShift (discLetters Cat r.program c.1).length
          (2 * (cupBlocks Cat r.program p (Record.gapPlan Cat K r)).flatten.length)) Ea := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨Δi, hΔi, hF, hh, hroot⟩ := hlink
  have hP := partsAt'_eq_env Cat leg cands K r i hi
  rw [he', nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)] at hP
  rw [hP] at hΔi
  simp only [nodeParts] at hΔi
  rcases hC : (r.exprLegs K a).bind (fun la => splitItems r.program n la.2) with _ | c <;>
    simp only [hC, reduceCtorEq] at hΔi
  rcases hA : (Record.envParts' Cat leg cands K r i a).disc with _ | da <;>
    simp only [hA, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hΔi
  obtain ⟨ha, hda'⟩ := envParts'_disc Cat leg cands K r hA
  subst hΔi
  obtain ⟨hva, hpa, hna, hX⟩ := hpl c da hC hda'
  have h1 := DiscInsE.insCupsShift (isDisc := isDiscL) (splitAt := splitAtL) (cutAt := cutAtL)
    (cupBlocks Cat r.program p (Record.gapPlan Cat K r))
    (fun j => ([], Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_l] o,
      .cup ((cupBlocks Cat r.program p (Record.gapPlan Cat K r)).getD j []).length
        (((cupBlocks Cat r.program p (Record.gapPlan Cat K r)).take j).map List.length).sum))
    (.refl da (Record.letterEs' Cat K r leg cands ext a (Record.childOff Cat K r i [Step.compL] o)).1) hva hpa hna hX
  obtain ⟨E0, h2, hs⟩ := DiscInsE.sub (fun e he => by
    rw [Record.letterEs', dite_eq_left_of_eq_true (eq_true hi)]
    simp only [he', ha, dite_true, hC, hA, List.mem_cons]
    exact Or.inr (Or.inr he)) hh
  exact ⟨c, da, E0, rfl, hda', da, hda', hF, h1.trans h2, fun e he => hroot e (hs e he)⟩

/-- **The children of a composite of maps, in the inner image of the disc of the node**: where the disc of the first
node is kept, it is the disc of the node with the same history and map; otherwise as for `compParts`. -/
theorem Record.dLink_child_mcomp_exact {i o a b : ℕ} (he : r.exprs[i]? = some (.mcomp a b)) {Pth : List Step}
    {F : Disc Letter (Section14Composite.Piece P)} {σ : ℕ → ℕ} {E' : List LetterEntry}
    (hlink : Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E') :
    (∃ Ea, Record.DLinkDisc Cat K r leg cands ext Δr a (Record.childOff Cat K r i [Step.compL] o) Pth F σ Ea) ∨
    (∃ (l : Term Letter (Section14Composite.Piece P)) (bb : Body Letter (Section14Composite.Piece P))
      (G : Disc Letter (Section14Composite.Piece P)) (Wp : List Step) (s σG : ℕ → ℕ)
      (B : Body Letter (Section14Composite.Piece P)) (Eb : List LetterEntry),
      (Record.partsAt' Cat leg cands K r a).port = some l ∧ (Record.partsAt' Cat leg cands K r b).body = some bb ∧
      EndWrap (𝐊) G F Wp s ∧ G = .local (l.src (𝐊)) (some l) B ∧
      (∀ j < (bb.front (𝐊)).length, σ j = s (σG j)) ∧ (∀ j < (bb.front (𝐊)).length, σG j < (G.front (𝐊)).length) ∧
      BodyInsAt (𝐊) bb B σG ∧
      Record.DLinkPort Cat K r leg cands ext Δr a (Record.childOff Cat K r i [Step.compL] o)
        (Pth ++ Wp ++ [Step.compL]) l ∧
      Record.DLinkBody Cat K r leg cands ext Δr b (Record.childOff Cat K r i [Step.compR] o)
        (Pth ++ Wp ++ [Step.compR]) B .nil σG Eb) := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨Δi, hΔi, hF, hh, hroot⟩ := id hlink
  have hP := partsAt'_eq_env Cat leg cands K r i hi
  rw [he', nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)] at hP
  have hΔi' := hΔi
  rw [hP] at hΔi'
  simp only [nodeParts, regroupParts] at hΔi'
  -- the composite case
  have hcomp : (compParts Cat r.program (Record.envParts' Cat leg cands K r i a)
      (Record.envParts' Cat leg cands K r i b)).disc = some Δi →
      (∀ (ha : a < i) (hb : b < i), (Record.letterEs' Cat K r leg cands ext i o).1 =
        innerL [Step.compL] (Record.letterEs' Cat K r leg cands ext a (Record.childOff Cat K r i [Step.compL] o)).2.2 ++
          prefL [Step.compR] (Record.letterEs' Cat K r leg cands ext b (Record.childOff Cat K r i [Step.compR] o)).2.1) →
    (∃ Ea, Record.DLinkDisc Cat K r leg cands ext Δr a (Record.childOff Cat K r i [Step.compL] o) Pth F σ Ea) ∨
      (∃ (l : Term Letter (Section14Composite.Piece P)) (bb : Body Letter (Section14Composite.Piece P))
        (G : Disc Letter (Section14Composite.Piece P)) (Wp : List Step) (s σG : ℕ → ℕ)
        (B : Body Letter (Section14Composite.Piece P)) (Eb : List LetterEntry),
        (Record.partsAt' Cat leg cands K r a).port = some l ∧ (Record.partsAt' Cat leg cands K r b).body = some bb ∧
        EndWrap (𝐊) G F Wp s ∧ G = .local (l.src (𝐊)) (some l) B ∧
        (∀ j < (bb.front (𝐊)).length, σ j = s (σG j)) ∧ (∀ j < (bb.front (𝐊)).length, σG j < (G.front (𝐊)).length) ∧
        BodyInsAt (𝐊) bb B σG ∧
        Record.DLinkPort Cat K r leg cands ext Δr a (Record.childOff Cat K r i [Step.compL] o)
          (Pth ++ Wp ++ [Step.compL]) l ∧
        Record.DLinkBody Cat K r leg cands ext Δr b (Record.childOff Cat K r i [Step.compR] o)
          (Pth ++ Wp ++ [Step.compR]) B .nil σG Eb) := by
    intro hc hL
    unfold compParts at hc
    rcases hl : (Record.envParts' Cat leg cands K r i a).port with _ | l <;>
      rcases hb : (Record.envParts' Cat leg cands K r i b).body with _ | bb <;>
      simp only [hl, hb, reduceCtorEq] at hc
    split_ifs at hc with hat
    · simp only [discParts, Option.some.injEq] at hc
      have ha : a < i := by by_contra h; simp [Record.envParts', h] at hl
      have hb' : b < i := by by_contra h; simp [Record.envParts', h] at hb
      have hl' : (Record.partsAt' Cat leg cands K r a).port = some l := by simpa [Record.envParts', ha] using hl
      have hbb : (Record.partsAt' Cat leg cands K r b).body = some bb := by simpa [Record.envParts', hb'] using hb
      subst hc
      obtain ⟨G, Wp, s, σG, B, Eb, h1, h2, h3, h4, h5, h6, h7⟩ :=
        Record.dLink_comp_exact hl' hbb hΔi (hL ha hb') hlink
      exact Or.inr ⟨l, bb, G, Wp, s, σG, B, Eb, hl', hbb, h1, h2, h3, h4, h5, h6, h7⟩
  have hLc : ∀ (ha : a < i) (hb : b < i), ¬ (∃ Δa t T, (Record.envParts' Cat leg cands K r i a).disc = some Δa ∧
      (Record.envParts' Cat leg cands K r i b).port = some t ∧ (r.exprLegs K b).map Prod.snd = some T ∧
      t.atoms = 0 ∧ GapsOK Cat r.program Δa T) →
      (Record.letterEs' Cat K r leg cands ext i o).1 =
        innerL [Step.compL] (Record.letterEs' Cat K r leg cands ext a (Record.childOff Cat K r i [Step.compL] o)).2.2 ++
          prefL [Step.compR] (Record.letterEs' Cat K r leg cands ext b (Record.childOff Cat K r i [Step.compR] o)).2.1 := by
    intro ha hb hnk
    rw [Record.letterEs', dite_eq_left_of_eq_true (eq_true hi)]
    simp only [he', ha, hb, dite_true]
    split
    · rename_i Δa t T hA hB hT
      rw [ite_eq_right (fun hc => hnk ⟨Δa, t, T, hA, hB, hT, hc⟩)]
    · rfl
  rcases hA : (Record.envParts' Cat leg cands K r i a).disc with _ | Δa <;>
    rcases hB : (Record.envParts' Cat leg cands K r i b).port with _ | t <;>
    rcases hT : (r.exprLegs K b).map Prod.snd with _ | T <;>
    simp only [hA, hB, hT] at hΔi'
  all_goals try exact hcomp hΔi' (fun ha hb => hLc ha hb (by rintro ⟨Δa', t', T', h1, h2, h3, -⟩; simp_all))
  by_cases hc : t.atoms = 0 ∧ GapsOK Cat r.program Δa T
  · rw [ite_eq_left hc] at hΔi'
    simp only [discParts, Option.some.injEq] at hΔi'
    subst hΔi'
    obtain ⟨ha, hda⟩ := envParts'_disc Cat leg cands K r hA
    have hb : b < i := by by_contra h; simp [Record.envParts', h] at hB
    obtain ⟨E0, h2, hs⟩ := DiscInsE.sub (E0 := (Record.letterEs' Cat K r leg cands ext a
        (Record.childOff Cat K r i [Step.compL] o)).1) (fun e he => by
      rw [Record.letterEs', dite_eq_left_of_eq_true (eq_true hi)]
      simp only [he', ha, hb, dite_true, hA, hB, hT, hc, and_self, ite_true, List.mem_cons]
      exact Or.inr he) hh
    exact Or.inl ⟨E0, Δa, hda, hF, h2, fun e he => hroot e (hs e he)⟩
  · rw [ite_eq_right hc] at hΔi'
    exact hcomp hΔi' (fun ha hb => hLc ha hb (by rintro ⟨Δa', t', T', h1, h2, h3, h4⟩; simp_all))

end SymPlGH.Paper.Section14Record
