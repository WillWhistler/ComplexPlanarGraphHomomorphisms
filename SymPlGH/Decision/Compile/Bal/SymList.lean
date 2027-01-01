module

public import SymPlGH.Decision.Compile.Bal.SymTerms
public import SymPlGH.Decision.Compile.Bal.Listed

/-!
# Symbolic readings of the listed terms

Lemma 43.1 (computing the list) and Lemma 43.2. A diagram expression has a symbolic value
built along its definition (`Shape.stv`): products, tensor products, adjoints, projections at the
identities and associators, and the actions at the unitors. In a model it evaluates to the reading of
the value of the diagram (`Model.eval_stv`), and the symbolic listed terms of the spaces `H`
(`Shape.shterms`) evaluate to the readings of the listed terms (`Model.eval_shterms`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile SymPlGH.Decision.Run

namespace Shape

variable (s : Shape) (Ms : ℕ → SM)

/-- **The symbolic value of a diagram expression**, when it is well typed. -/
def stv : UTm → Option (Word s.Sym × Word s.Sym × SM)
  | .id W => some (s.wS W, s.wS W, s.sP Ms (s.sl (s.wS W)))
  | .comp f g => match stv f, stv g with
    | some (U, V, F), some (V', W, G) => if V = V' then some (U, W, s.scomp (s.sl U) (s.sl V) (s.sl W) G F)
      else none
    | _, _ => none
  | .tensor f g => match stv f, stv g with
    | some (U, V, F), some (U', V', G) =>
      some (.tensor U U', .tensor V V', s.stens Ms (s.sl U) (s.sl V) (s.sl U') (s.sl V') F G)
    | _, _ => none
  | .adj f => (stv f).map fun r => (r.2.1, r.1, s.sadj (s.sl r.1) (s.sl r.2.1) r.2.2)
  | .assoc U V W => some (.tensor (.tensor (s.wS U) (s.wS V)) (s.wS W),
      .tensor (s.wS U) (.tensor (s.wS V) (s.wS W)), s.sA Ms (s.sl (s.wS U)) (s.sl (s.wS V)) (s.sl (s.wS W)))
  | .assocI U V W => some (.tensor (s.wS U) (.tensor (s.wS V) (s.wS W)),
      .tensor (.tensor (s.wS U) (s.wS V)) (s.wS W), s.sAI Ms (s.sl (s.wS U)) (s.sl (s.wS V)) (s.sl (s.wS W)))
  | .lu U => some (.tensor .empty (s.wS U), s.wS U, s.slu Ms (s.sl (s.wS U)))
  | .luI U => some (s.wS U, .tensor .empty (s.wS U), s.sluI Ms (s.sl (s.wS U)))
  | .ru U => some (.tensor (s.wS U) .empty, s.wS U, s.sru Ms (s.sl (s.wS U)))
  | .ruI U => some (s.wS U, .tensor (s.wS U) .empty, s.sruI Ms (s.sl (s.wS U)))
  | .gen k => if k < s.allSym.length then
      some (s.canonS (s.gen k).1, s.canonS (s.gen k).2.1, Ms (s.gen k).2.2) else none

/-- A symbolic value between the words `U`, `V`. -/
def satUV (U V : Word s.Sym) : Option (Word s.Sym × Word s.Sym × SM) → Option SM
  | some (U', V', F) => if U' = U ∧ V' = V then some F else none
  | none => none

/-- The symbolic values of the diagrams listed for the words `U`, `V`. -/
def slvals (U V : Word s.Sym) : List SM :=
  s.queries.flatMap fun e => if s.canonS e.1 = U ∧ s.canonS e.2.1 = V then
    e.2.2.filterMap fun t => s.satUV U V ((decT t).bind (s.stv Ms)) else []

/-- The symbolic listed terms `(b 1_V)(1_i s)`. -/
def sbterms (i j : Option s.Rem) (U V : Word s.Sym) : List SM :=
  s.bmaps.flatMap fun b =>
    if b.1 = s.ocode i ∧ b.2.1 = s.ocode j then
      (s.slvals Ms U (.tensor (s.canonS b.2.2.1) V)).map fun Sg =>
        s.sterm Ms (s.rl i) (s.sl U) (s.sl (s.canonS b.2.2.1)) (s.sl V) (s.rl j) (Ms b.2.2.2) Sg
    else []

/-- The symbolic listed terms `(ρ 1_V)(1_i s)`. -/
def srterms (i j : Option s.Rem) (U V : Word s.Sym) : List SM :=
  if i = j then
    (s.slvals Ms U (.tensor .empty V)).map fun Sg =>
      s.sterm Ms (s.rl i) (s.sl U) [0] (s.sl V) (s.rl j) (s.sru Ms (s.rl i)) Sg
  else []

/-- All symbolic listed terms of `H(iU, jV)`. -/
def shterms (i j : Option s.Rem) (U V : Word s.Sym) : List SM :=
  s.sbterms Ms i j U V ++ s.srterms Ms i j U V

end Shape

/-- Two lists with equal images under `f` and `g` have equal images under compatible `F` and `G`. -/
theorem map_eq_map_of {α β γ δ : Type*} {f : α → γ} {g : β → γ} {F : α → δ} {G : β → δ} :
    ∀ {l₁ : List α} {l₂ : List β}, l₁.map f = l₂.map g → (∀ a b, f a = g b → F a = G b) →
      l₁.map F = l₂.map G
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: l₁, b :: l₂, h, H => by
    simp only [List.map_cons, List.cons.injEq] at h ⊢
    exact ⟨H a b h.1, map_eq_map_of h.2 H⟩

namespace Model

variable {s : Shape} {A : ℕ → FM} (M : Model s A) {Ms : ℕ → SM} {y : ℕ → ℝ}

/-- Evaluated symbolic values. -/
def evS (y : ℕ → ℝ) (o : Option (Word s.Sym × Word s.Sym × SM)) : Option (Word s.Sym × Word s.Sym × FM) :=
  o.map fun r => (r.1, r.2.1, SM.eval y r.2.2)

/-- Read values. -/
def rdV (o : Option (Σ U V : Word s.Sym, real M.D U ⟶ real M.D V)) : Option (Word s.Sym × Word s.Sym × FM) :=
  o.map fun r => (r.1, r.2.1, M.r.read r.2.2)

omit M in
/-- The code list of a numbered symmetric word is nonempty. -/
theorem wS_ne (W : Word ℕ) : s.sl (s.wS W) ≠ [] := s.sl_ne _

/-- **The symbolic value of a diagram evaluates to the reading of its value.** -/
theorem eval_stv (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) (hS : M.SlotsRead) :
    ∀ t : UTm, evS y (s.stv Ms t) = M.rdV (M.tv t)
  | .id W => by
    simp only [Shape.stv, tv, evS, rdV, Option.map_some, M.eval_sP_id hM (M.ol_real _) (wS_ne W)]
  | .comp f g => by
    have ihf := eval_stv hM hS f
    have ihg := eval_stv hM hS g
    simp only [Shape.stv, tv]
    rcases hf : M.tv f with _ | ⟨U, V, φ⟩ <;> rw [hf] at ihf <;>
      rcases hsf : s.stv Ms f with _ | ⟨U₁, V₁, F⟩ <;> rw [hsf] at ihf <;>
      simp only [evS, rdV, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq,
        Prod.mk.injEq] at ihf
    · rfl
    obtain ⟨rfl, rfl, hF⟩ := ihf
    rcases hg : M.tv g with _ | ⟨V', W, ψ⟩ <;> rw [hg] at ihg <;>
      rcases hsg : s.stv Ms g with _ | ⟨V₂, W₂, G⟩ <;> rw [hsg] at ihg <;>
      simp only [evS, rdV, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq,
        Prod.mk.injEq] at ihg
    · rfl
    obtain ⟨rfl, rfl, hG⟩ := ihg
    dsimp only
    by_cases hV : V₁ = V₂
    · subst hV
      rw [ite_of rfl, dite_of rfl]
      simp only [evS, rdV, Option.map_some, eqToHom_refl, Category.id_comp]
      rw [M.eval_scomp (M.ol_real _) (M.ol_real _) (M.ol_real _) hF hG]
    · rw [ite_of_not hV, dite_of_not hV]; rfl
  | .tensor f g => by
    have ihf := eval_stv hM hS f
    have ihg := eval_stv hM hS g
    simp only [Shape.stv, tv]
    rcases hf : M.tv f with _ | ⟨U, V, φ⟩ <;> rw [hf] at ihf <;>
      rcases hsf : s.stv Ms f with _ | ⟨U₁, V₁, F⟩ <;> rw [hsf] at ihf <;>
      simp only [evS, rdV, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq,
        Prod.mk.injEq] at ihf
    · rfl
    obtain ⟨rfl, rfl, hF⟩ := ihf
    rcases hg : M.tv g with _ | ⟨U', V', ψ⟩ <;> rw [hg] at ihg <;>
      rcases hsg : s.stv Ms g with _ | ⟨U₂, V₂, G⟩ <;> rw [hsg] at ihg <;>
      simp only [evS, rdV, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq,
        Prod.mk.injEq] at ihg
    · rfl
    obtain ⟨rfl, rfl, hG⟩ := ihg
    dsimp only
    simp only [evS, rdV, Option.map_some]
    rw [M.eval_stens hM (M.ol_real _) (M.ol_real _) (M.ol_real _) (M.ol_real _) (s.sl_ne _) hF hG]
  | .adj f => by
    have ihf := eval_stv hM hS f
    simp only [Shape.stv, tv]
    rcases hf : M.tv f with _ | ⟨U, V, φ⟩ <;> rw [hf] at ihf <;>
      rcases hsf : s.stv Ms f with _ | ⟨U₁, V₁, F⟩ <;> rw [hsf] at ihf <;>
      simp only [evS, rdV, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq,
        Prod.mk.injEq] at ihf
    · rfl
    obtain ⟨rfl, rfl, hF⟩ := ihf
    simp only [evS, rdV, Option.map_some]
    rw [M.eval_sadj (M.ol_real _) (M.ol_real _) hF]
  | .assoc U V W => by
    simp only [Shape.stv, tv, evS, rdV, Option.map_some,
      M.eval_sA hM (M.ol_real _) (M.ol_real _) (M.ol_real _) (wS_ne U)]
  | .assocI U V W => by
    simp only [Shape.stv, tv, evS, rdV, Option.map_some,
      M.eval_sAI hM (M.ol_real _) (M.ol_real _) (M.ol_real _) (wS_ne U)]
  | .lu U => by
    simp only [Shape.stv, tv, evS, rdV, Option.map_some, M.eval_slu hM (M.ol_real _) (wS_ne U)]
  | .luI U => by
    simp only [Shape.stv, tv, evS, rdV, Option.map_some, M.eval_sluI hM (M.ol_real _) (wS_ne U)]
  | .ru U => by
    simp only [Shape.stv, tv, evS, rdV, Option.map_some, M.eval_sru hM (M.ol_real _) (wS_ne U)]
  | .ruI U => by
    simp only [Shape.stv, tv, evS, rdV, Option.map_some, M.eval_sruI hM (M.ol_real _) (wS_ne U)]
  | .gen k => by
    simp only [Shape.stv, tv]
    by_cases hk : k < s.allSym.length
    · rw [ite_of hk, ite_of hk]
      simp only [evS, rdV, Option.map_some, base, hM]
      rw [M.read_ofR (hS.symGen _ (s.gen_mem hk)).2.2]
    · rw [ite_of_not hk, ite_of_not hk]; rfl

/-- The symbolic listed values evaluate to the readings of the listed diagrams. -/
theorem eval_slvals (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) (hS : M.SlotsRead) (U V : Word s.Sym) :
    (s.slvals Ms U V).map (SM.eval y) = (M.lvals U V).map M.r.read := by
  simp only [Shape.slvals, lvals, List.map_flatMap]
  refine List.flatMap_congr fun e _ => ?_
  by_cases hc : s.canonS e.1 = U ∧ s.canonS e.2.1 = V
  · rw [ite_of hc, ite_of hc, List.map_filterMap, List.map_filterMap]
    refine List.filterMap_congr rfl fun t _ => ?_
    rcases decT t with _ | u
    · rfl
    · simp only [Option.bind_some]
      have h := M.eval_stv hM hS u
      rcases htv : M.tv u with _ | ⟨U', V', φ⟩ <;> rw [htv] at h <;>
        rcases hsv : s.stv Ms u with _ | ⟨U₁, V₁, F⟩ <;> rw [hsv] at h <;>
        simp only [evS, rdV, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq,
          Prod.mk.injEq] at h
      · rfl
      obtain ⟨rfl, rfl, hF⟩ := h
      simp only [Shape.satUV, atUV]
      by_cases hUV : U₁ = U ∧ V₁ = V
      · obtain ⟨rfl, rfl⟩ := hUV
        rw [ite_of ⟨rfl, rfl⟩, dite_of ⟨rfl, rfl⟩]
        simp only [Option.map_some, eqToHom_refl, Category.id_comp, Category.comp_id, hF]
      · rw [ite_of_not hUV, dite_of_not hUV]; rfl
  · rw [ite_of_not hc, ite_of_not hc]; rfl

/-- The symbolic terms of `H` at remainders and words evaluate to the readings of the terms of `H`
    in the model. -/
theorem eval_shterms (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) (hS : M.SlotsRead) (i j : Option s.Rem)
    (U V : Word s.Sym) : (s.shterms Ms i j U V).map (SM.eval y) = (M.hterms i j U V).map M.r.read := by
  simp only [Shape.shterms, hterms, List.map_append]
  congr 1
  · simp only [Shape.sbterms, bterms, List.map_flatMap]
    refine List.flatMap_congr fun b hbm => ?_
    by_cases hc : b.1 = s.ocode i ∧ b.2.1 = s.ocode j
    · rw [ite_of hc, ite_of hc]
      have hv := M.eval_slvals hM hS U (.tensor (s.canonS b.2.2.1) V)
      have hb : SM.eval y (Ms b.2.2.2) = M.r.read (M.ofR (s.mat A b.2.2.2) :
          rem M.R i ⊗ real M.D (s.canonS b.2.2.1) ⟶ rem M.R j) := by
        rw [hM]; exact (M.read_ofR (hS.bmap b hbm i j hc.1 hc.2).2.2).symm
      rw [List.map_map, List.map_map]
      exact map_eq_map_of hv fun Sg σ hSg => M.eval_sterm hM _ _ hb hSg
    · rw [ite_of_not hc, ite_of_not hc]; rfl
  · unfold Shape.srterms rterms
    by_cases hij : i = j
    · subst hij
      rw [ite_of rfl, dite_of rfl, List.map_map, List.map_map]
      refine map_eq_map_of (M.eval_slvals hM hS _ _) fun Sg σ hSg => ?_
      exact M.eval_sterm hM (i := i) (j := i) (B := .empty) (ρ_ (rem M.R i)).hom σ
        (M.eval_sru hM (M.ol_rem i) (s.rl_ne i)) hSg
    · rw [ite_of_not hij, dite_of_not hij]; rfl

end Model

end SymPlGH.Decision.Compile.Bal
