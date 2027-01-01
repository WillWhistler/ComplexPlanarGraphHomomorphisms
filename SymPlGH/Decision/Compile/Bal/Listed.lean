module

public import SymPlGH.Decision.Compile.Bal.Shape

/-!
# Listed diagrams and the spaces `H`

Lemma 43.1 (each diagram of the list is a finite expression in the listed
maps, identities, composition, tensor and adjoint) and Lemma 43.2: `H(iU,jV) = Σ_b (b 1_V)(1_i 𝒮(U,BV))`.
A diagram is an expression (`UTm`) in the listed symmetric generators, identities, composition,
tensor products, adjoints and the coherence maps; a shape lists, for finitely many pairs of words, the
token lists of diagrams (`Shape.queries`). In a model a well-typed diagram has a value between its
words (`Model.tv`), and the values of the diagrams listed for a pair of words (`Model.lvals`) are
symmetric maps of any data read from the shape (`Model.lvals_mem`). The listed terms of `H(iU, jV)`
(`Model.hterms`) are the maps `(b 1_V)(1_i s)` and `(ρ 1_V)(1_i s)` with `s` a listed diagram; a map is
a *listed member* (`Model.LMem`) when it is a combination of them, and listed members lie in `H`
(`Model.LMem.mem_H`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile

/-- **Diagram expressions**: identities, composites, tensor products, adjoints, the coherence maps
and the listed symmetric generators (by index). Words are in letter numbers. -/
inductive UTm where
  | id (W : Word ℕ)
  | comp (f g : UTm)
  | tensor (f g : UTm)
  | adj (f : UTm)
  | assoc (U V W : Word ℕ)
  | assocI (U V W : Word ℕ)
  | lu (U : Word ℕ)
  | luI (U : Word ℕ)
  | ru (U : Word ℕ)
  | ruI (U : Word ℕ)
  | gen (k : ℕ)

/-- One step of the reading of postfix diagram tokens: an even token `2w` is a word token `w`
(`wstep`), an odd token `2o + 1` an operation `o` on the stacks of words and diagrams. -/
def tstep : Option (List (Word ℕ) × List UTm) → ℕ → Option (List (Word ℕ) × List UTm)
  | some (ws, ts), t =>
    if t % 2 = 0 then (wstep (some ws) (t / 2)).map fun ws' => (ws', ts)
    else match (t - 1) / 2, ws, ts with
      | 0, W :: ws, ts => some (ws, .id W :: ts)
      | 1, ws, g :: f :: ts => some (ws, .comp f g :: ts)
      | 2, ws, g :: f :: ts => some (ws, .tensor f g :: ts)
      | 3, ws, f :: ts => some (ws, .adj f :: ts)
      | 4, W :: V :: U :: ws, ts => some (ws, .assoc U V W :: ts)
      | 5, W :: V :: U :: ws, ts => some (ws, .assocI U V W :: ts)
      | 6, U :: ws, ts => some (ws, .lu U :: ts)
      | 7, U :: ws, ts => some (ws, .luI U :: ts)
      | 8, U :: ws, ts => some (ws, .ru U :: ts)
      | 9, U :: ws, ts => some (ws, .ruI U :: ts)
      | o + 10, ws, ts => some (ws, .gen o :: ts)
      | _, _, _ => none
  | none, _ => none

/-- The diagram of a token list. -/
def decT (l : List ℕ) : Option UTm :=
  match l.foldl tstep (some ([], [])) with
  | some ([], [t]) => some t
  | _ => none

namespace Shape

variable (s : Shape)

/-- The symmetric word of a word in letter numbers. -/
def wS (W : Word ℕ) : Word s.Sym := wdec s.decS W

/-- The symmetric generator with index `k`. -/
def gen (k : ℕ) : List ℕ × List ℕ × ℕ := s.allSym.getD k ([], [], 0)

/-- The `k`-th listed symmetric generator lies in the list of all symmetric generators. -/
theorem gen_mem {k : ℕ} (hk : k < s.allSym.length) : s.gen k ∈ s.allSym := by
  rw [gen, List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _

end Shape

namespace Model

variable {s : Shape} {A : ℕ → FM} (M : Model s A)

/-- The listed symmetric generator `g` as a map between its words. -/
def base (g : List ℕ × List ℕ × ℕ) : real M.D (s.canonS g.1) ⟶ real M.D (s.canonS g.2.1) :=
  M.ofR (s.mat A g.2.2)

/-- **The value of a diagram** in the model, when it is well typed. -/
def tv : UTm → Option (Σ U V : Word s.Sym, real M.D U ⟶ real M.D V)
  | .id W => some ⟨s.wS W, s.wS W, 𝟙 _⟩
  | .comp f g => match tv f, tv g with
    | some ⟨U, V, φ⟩, some ⟨V', W, ψ⟩ =>
      if h : V = V' then some ⟨U, W, φ ≫ eqToHom (congrArg (real M.D) h) ≫ ψ⟩ else none
    | _, _ => none
  | .tensor f g => match tv f, tv g with
    | some ⟨U, V, φ⟩, some ⟨U', V', ψ⟩ => some ⟨.tensor U U', .tensor V V', φ ⊗ₘ ψ⟩
    | _, _ => none
  | .adj f => (tv f).map fun r => ⟨r.2.1, r.1, M.d.adjoint r.2.2⟩
  | .assoc U V W => some ⟨.tensor (.tensor (s.wS U) (s.wS V)) (s.wS W),
      .tensor (s.wS U) (.tensor (s.wS V) (s.wS W)), (α_ _ _ _).hom⟩
  | .assocI U V W => some ⟨.tensor (s.wS U) (.tensor (s.wS V) (s.wS W)),
      .tensor (.tensor (s.wS U) (s.wS V)) (s.wS W), (α_ _ _ _).inv⟩
  | .lu U => some ⟨.tensor .empty (s.wS U), s.wS U, (λ_ _).hom⟩
  | .luI U => some ⟨s.wS U, .tensor .empty (s.wS U), (λ_ _).inv⟩
  | .ru U => some ⟨.tensor (s.wS U) .empty, s.wS U, (ρ_ _).hom⟩
  | .ruI U => some ⟨s.wS U, .tensor (s.wS U) .empty, (ρ_ _).inv⟩
  | .gen k => if k < s.allSym.length then some ⟨_, _, M.base (s.gen k)⟩ else none

/-- A value between the words `U`, `V`. -/
def atUV (U V : Word s.Sym) : Option (Σ U V : Word s.Sym, real M.D U ⟶ real M.D V) →
    Option (real M.D U ⟶ real M.D V)
  | some ⟨U', V', φ⟩ => if h : U' = U ∧ V' = V then
      some (eqToHom (congrArg (real M.D) h.1.symm) ≫ φ ≫ eqToHom (congrArg (real M.D) h.2)) else none
  | none => none

/-- **The values of the diagrams listed for the words `U`, `V`.** -/
def lvals (U V : Word s.Sym) : List (real M.D U ⟶ real M.D V) :=
  s.queries.flatMap fun e => if s.canonS e.1 = U ∧ s.canonS e.2.1 = V then
    e.2.2.filterMap fun t => M.atUV U V ((decT t).bind M.tv) else []

/-- The listed terms `(b 1_V)(1_i s)`. -/
def bterms (i j : Option s.Rem) (U V : Word s.Sym) : List (normal M.R M.D i U ⟶ normal M.R M.D j V) :=
  s.bmaps.flatMap fun b =>
    if b.1 = s.ocode i ∧ b.2.1 = s.ocode j then
      (M.lvals U (.tensor (s.canonS b.2.2.1) V)).map fun σ =>
        term (M.ofR (s.mat A b.2.2.2) : rem M.R i ⊗ real M.D (s.canonS b.2.2.1) ⟶ rem M.R j) σ
    else []

/-- The listed terms `(ρ 1_V)(1_i s)`. -/
def rterms (i j : Option s.Rem) (U V : Word s.Sym) : List (normal M.R M.D i U ⟶ normal M.R M.D j V) :=
  if h : i = j then
    (M.lvals U (.tensor .empty V)).map fun σ =>
      term (R := M.R) (B := .empty) (h ▸ (ρ_ (rem M.R i)).hom) σ
  else []

/-- All listed terms of `H(iU, jV)`. -/
def hterms (i j : Option s.Rem) (U V : Word s.Sym) : List (normal M.R M.D i U ⟶ normal M.R M.D j V) :=
  M.bterms i j U V ++ M.rterms i j U V

/-- **Listed members** of `H(iU, jV)`: combinations of the listed terms. -/
def LMem (i : Option s.Rem) (U : Word s.Sym) (j : Option s.Rem) (V : Word s.Sym)
    (m : normal M.R M.D i U ⟶ normal M.R M.D j V) : Prop :=
  m ∈ Submodule.span ℂ {f | f ∈ M.hterms i j U V}

variable {M} {Dt : M.WData}

/-- The identification between realizations of equal symmetric words lies in every family of
    symmetric spaces. -/
theorem eqToHom_mem (𝒮 : SymmetricSpaces M.D M.d) {U V : Word s.Sym} (h : U = V) :
    eqToHom (congrArg (real M.D) h) ∈ 𝒮.S U V := by
  subst h; exact 𝒮.id_mem _

/-- In matching data, a listed symmetric generator whose matrix is the reading of a map gives a map
    of the symmetric spaces. -/
theorem base_mem (hD : Dt.Matches) (g : List ℕ × List ℕ × ℕ) (hg : g ∈ s.allSym)
    (hr : ∃ f : real M.D (s.canonS g.1) ⟶ real M.D (s.canonS g.2.1), M.r.read f = s.mat A g.2.2) :
    M.base g ∈ Dt.sym.S (s.canonS g.1) (s.canonS g.2.1) :=
  gen_mem_genSpaces _ _ ((hD.gens _ _ _).2 ⟨g, hg, rfl, rfl, M.read_ofR hr⟩)

/-- **Values of diagrams are symmetric maps.** -/
theorem tv_mem (hD : Dt.Matches)
    (hr : ∀ g ∈ s.allSym, ∃ f : real M.D (s.canonS g.1) ⟶ real M.D (s.canonS g.2.1),
      M.r.read f = s.mat A g.2.2) :
    ∀ (t : UTm) (r : Σ U V : Word s.Sym, real M.D U ⟶ real M.D V), M.tv t = some r → r.2.2 ∈ Dt.sym.S _ _
  | .id W, r, h => by
    simp only [tv, Option.some.injEq] at h; subst h; exact Dt.sym.id_mem _
  | .comp f g, r, h => by
    simp only [tv] at h
    rcases hf : M.tv f with _ | ⟨U, V, φ⟩
    · simp [hf] at h
    rcases hg : M.tv g with _ | ⟨V', W, ψ⟩
    · simp [hf, hg] at h
    simp only [hf, hg] at h
    split_ifs at h with hV
    simp only [Option.some.injEq] at h
    subst h
    exact Dt.sym.comp_mem (tv_mem hD hr f _ hf)
      (Dt.sym.comp_mem (eqToHom_mem _ hV) (tv_mem hD hr g _ hg))
  | .tensor f g, r, h => by
    simp only [tv] at h
    rcases hf : M.tv f with _ | ⟨U, V, φ⟩
    · simp [hf] at h
    rcases hg : M.tv g with _ | ⟨U', V', ψ⟩
    · simp [hf, hg] at h
    simp only [hf, hg, Option.some.injEq] at h
    subst h
    exact Dt.sym.tensor_mem (tv_mem hD hr f _ hf) (tv_mem hD hr g _ hg)
  | .adj f, r, h => by
    simp only [tv] at h
    obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.1 h
    exact Dt.sym.adjoint_mem (tv_mem hD hr f _ hr')
  | .assoc U V W, r, h => by
    simp only [tv, Option.some.injEq] at h; subst h; exact Dt.sym.assoc_mem _ _ _
  | .assocI U V W, r, h => by
    simp only [tv, Option.some.injEq] at h; subst h; exact Dt.sym.assoc_inv_mem _ _ _
  | .lu U, r, h => by
    simp only [tv, Option.some.injEq] at h; subst h; exact Dt.sym.leftUnitor_mem _
  | .luI U, r, h => by
    simp only [tv, Option.some.injEq] at h; subst h; exact Dt.sym.leftUnitor_inv_mem _
  | .ru U, r, h => by
    simp only [tv, Option.some.injEq] at h; subst h; exact Dt.sym.rightUnitor_mem _
  | .ruI U, r, h => by
    simp only [tv, Option.some.injEq] at h; subst h; exact Dt.sym.rightUnitor_inv_mem _
  | .gen k, r, h => by
    simp only [tv] at h
    split_ifs at h with hk
    simp only [Option.some.injEq] at h
    subst h
    exact base_mem hD _ (s.gen_mem hk) (hr _ (s.gen_mem hk))

/-- In matching data with every listed generator read by a map, the listed terms at `U, V` lie in
    the symmetric spaces. -/
theorem atUV_mem (hD : Dt.Matches)
    (hr : ∀ g ∈ s.allSym, ∃ f : real M.D (s.canonS g.1) ⟶ real M.D (s.canonS g.2.1),
      M.r.read f = s.mat A g.2.2) {U V : Word s.Sym} {t : UTm} {f : real M.D U ⟶ real M.D V}
    (h : M.atUV U V (M.tv t) = some f) : f ∈ Dt.sym.S U V := by
  rcases ht : M.tv t with _ | ⟨U', V', φ⟩ <;> rw [ht] at h
  · simp [atUV] at h
  · simp only [atUV] at h
    split_ifs at h with hUV
    simp only [Option.some.injEq] at h
    subst h
    exact Dt.sym.comp_mem (eqToHom_mem _ hUV.1.symm)
      (Dt.sym.comp_mem (tv_mem hD hr t _ ht) (eqToHom_mem _ hUV.2))

/-- When the stored symmetric generators are read by maps, every listed diagram lies in the
    symmetric spaces of the data. -/
theorem lvals_mem (hD : Dt.Matches)
    (hr : ∀ g ∈ s.allSym, ∃ f : real M.D (s.canonS g.1) ⟶ real M.D (s.canonS g.2.1),
      M.r.read f = s.mat A g.2.2) (U V : Word s.Sym) :
    ∀ σ ∈ M.lvals U V, σ ∈ Dt.sym.S U V := by
  intro σ hσ
  simp only [lvals, List.mem_flatMap] at hσ
  obtain ⟨e, -, hσ⟩ := hσ
  split_ifs at hσ
  · obtain ⟨t, -, ht⟩ := List.mem_filterMap.1 hσ
    rcases hdt : decT t with _ | u <;> rw [hdt] at ht
    · simp [atUV] at ht
    · exact atUV_mem hD hr ht
  · simp at hσ

/-- A term of a map read as a supplied map `b` lies in `H`. -/
theorem term_mem_of_read {i j : Option s.Rem} {U V W : Word s.Sym} (x : Dt.bs.idx i j)
    (hW : Dt.bs.word x = W) (f : rem M.R i ⊗ real M.D W ⟶ rem M.R j)
    (hf : M.r.read f = M.r.read (Dt.bs.map x)) {σ : real M.D U ⟶ real M.D W ⊗ real M.D V}
    (hσ : σ ∈ Dt.sym.S U (.tensor W V)) : term f σ ∈ H Dt.sym Dt.bs i U j V := by
  subst hW
  rw [M.r.read_injective hf]
  exact term_mem x hσ

/-- In matching data with the listed generators and maps `b` read by maps, the terms of the spaces
    `H` lie in them. -/
theorem hterms_mem (hD : Dt.Matches)
    (hr : ∀ g ∈ s.allSym, ∃ f : real M.D (s.canonS g.1) ⟶ real M.D (s.canonS g.2.1),
      M.r.read f = s.mat A g.2.2)
    (hb : ∀ b ∈ s.bmaps, ∀ (i j : Option s.Rem), b.1 = s.ocode i → b.2.1 = s.ocode j →
      ∃ f : rem M.R i ⊗ real M.D (s.canonS b.2.2.1) ⟶ rem M.R j, M.r.read f = s.mat A b.2.2.2)
    (i j : Option s.Rem) (U V : Word s.Sym) :
    ∀ f ∈ M.hterms i j U V, f ∈ H Dt.sym Dt.bs i U j V := by
  intro f hf
  rcases List.mem_append.1 hf with hf | hf
  · simp only [bterms, List.mem_flatMap] at hf
    obtain ⟨b, hbm, hf⟩ := hf
    split_ifs at hf with h
    · obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 hf
      obtain ⟨x, hxw, hxr⟩ := hD.bs_from b hbm i j h.1 h.2
      exact term_mem_of_read x hxw _ ((M.read_ofR (hb b hbm i j h.1 h.2)).trans hxr.symm)
        (lvals_mem hD hr _ _ σ hσ)
    · simp at hf
  · simp only [rterms] at hf
    split_ifs at hf with h
    · subst h
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 hf
      exact term_rho_mem (lvals_mem hD hr U (.tensor .empty V) σ hσ)
    · simp at hf

/-- **Listed members belong to `H`.** -/
theorem LMem.mem_H (hD : Dt.Matches)
    (hr : ∀ g ∈ s.allSym, ∃ f : real M.D (s.canonS g.1) ⟶ real M.D (s.canonS g.2.1),
      M.r.read f = s.mat A g.2.2)
    (hb : ∀ b ∈ s.bmaps, ∀ (i j : Option s.Rem), b.1 = s.ocode i → b.2.1 = s.ocode j →
      ∃ f : rem M.R i ⊗ real M.D (s.canonS b.2.2.1) ⟶ rem M.R j, M.r.read f = s.mat A b.2.2.2)
    {i : Option s.Rem} {U : Word s.Sym} {j : Option s.Rem} {V : Word s.Sym}
    {m : normal M.R M.D i U ⟶ normal M.R M.D j V} (h : M.LMem i U j V m) :
    m ∈ H Dt.sym Dt.bs i U j V :=
  Submodule.span_le.2 (fun f hf => hterms_mem hD hr hb i j U V f hf) h

end Model

end SymPlGH.Decision.Compile.Bal
