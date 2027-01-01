module

public import SymPlGH.Paper.Section14PlusDiscReaderLight
public import SymPlGH.Paper.Section14PlusDiscNodeStepBody

/-!
# The readers of the variables of `D⁺` at the local tensors of the fixed nodes (Section 14.10, Lemma 14.47)

The expansion of a fixed node is its local tensor with its legs, the same compressed expression as the map of the kinds
of its disc. Its letter entry (`LetterPart.loc`) follows that map through the cups placed later
(`discInsE_loc_atom`, `bodyInsE_loc_atom`, with `Disc.insT_atom`), so at every seat of the node the root entry of the
node lies at a path of the disc of the root where the local tensor stands. Its variables are all the variables of the
part of the seat (the count of the variables of the part, against the keys of the node), so the local tensor stands at
the first variable of the part (`vbAlong_eq_zero_of_count`) and carries the keys of the part there; with the same keys
in both texts, `readerKeys_loc` gives the readers (`Record.readerInv_fixedShape`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

section Along

variable {n : ℕ} {S : CouponSignature n}

/-- **The variables before the part at a path**: the first variable of the part at the path `p` of an expression,
counted from the first variable of the expression. -/
def vbAlong : CExpr S → List Step → ℕ
  | _, [] => 0
  | .comp f _, .compL :: p => vbAlong f p
  | .comp f g, .compR :: p => nVars f + vbAlong g p
  | .tensor f _, .tens_l :: p => vbAlong f p
  | .tensor f g, .tens_r :: p => nVars f + vbAlong g p
  | _, _ :: _ => 0

theorem nVars_comp' (f g : CExpr S) : nVars (CExpr.comp f g) = nVars f + nVars g := by
  show (CExpr.varKinds (CExpr.comp f g)).length = (CExpr.varKinds f).length + (CExpr.varKinds g).length
  simp [CExpr.varKinds]

theorem nVars_tensor' (f g : CExpr S) : nVars (CExpr.tensor f g) = nVars f + nVars g := by
  show (CExpr.varKinds (CExpr.tensor f g)).length = (CExpr.varKinds f).length + (CExpr.varKinds g).length
  simp [CExpr.varKinds]

/-- **A part at a path of a part at a place stands at the leaf `compressedBase` and the first variable `vbAlong`.** -/
theorem posAt_along {c : CExpr S} : ∀ (p : List Step) (c' e : CExpr S) (o i vb : ℕ), PosAt c c' o i vb →
    compressedSub c' p = some e → ∃ i', PosAt c e (compressedBase c' p o) i' (vb + vbAlong c' p)
  | [], c', e, o, i, vb, h, hp => by
      simp only [compressedSub, Option.some.injEq] at hp; subst hp
      exact ⟨i, by simpa [compressedBase, vbAlong] using h⟩
  | s :: p, c', e, o, i, vb, h, hp => by
      cases s <;> cases c' <;> simp only [compressedSub, reduceCtorEq] at hp
      · obtain ⟨i', h'⟩ := posAt_along p _ e _ _ _ h.compL hp
        exact ⟨i', by simpa [compressedBase, vbAlong] using h'⟩
      · obtain ⟨i', h'⟩ := posAt_along p _ e _ _ _ h.compR hp
        exact ⟨i', by simpa [compressedBase, vbAlong, Nat.add_assoc] using h'⟩
      · obtain ⟨i', h'⟩ := posAt_along p _ e _ _ _ h.tens_l hp
        exact ⟨i', by simpa [compressedBase, vbAlong] using h'⟩
      · obtain ⟨i', h'⟩ := posAt_along p _ e _ _ _ h.tens_r hp
        exact ⟨i', by simpa [compressedBase, vbAlong, Nat.add_assoc] using h'⟩

/-- The variables of a part at a path lie among those of the whole after `vbAlong`. -/
theorem vbAlong_add_le : ∀ (c : CExpr S) (p : List Step) (e : CExpr S), compressedSub c p = some e →
    vbAlong c p + nVars e ≤ nVars c
  | c, [], e, hp => by simp only [compressedSub, Option.some.injEq] at hp; subst hp; simp [vbAlong]
  | .comp f g, .compL :: p, e, hp => by
      have := vbAlong_add_le f p e hp; simp only [vbAlong, nVars_comp']; omega
  | .comp f g, .compR :: p, e, hp => by
      have := vbAlong_add_le g p e hp; simp only [vbAlong, nVars_comp']; omega
  | .tensor f g, .tens_l :: p, e, hp => by
      have := vbAlong_add_le f p e hp; simp only [vbAlong, nVars_tensor']; omega
  | .tensor f g, .tens_r :: p, e, hp => by
      have := vbAlong_add_le g p e hp; simp only [vbAlong, nVars_tensor']; omega
  | .comp _ _, .tens_l :: _, _, hp | .comp _ _, .tens_r :: _, _, hp | .tensor _ _, .compL :: _, _, hp
  | .tensor _ _, .compR :: _, _, hp => by simp [compressedSub] at hp
  | .occ _, _ :: _, _, hp | .read _, _ :: _, _, hp | .select _, _ :: _, _, hp | .table _ _ _, _ :: _, _, hp
  | .identity _, _ :: _, _, hp | .cup _, _ :: _, _, hp | .cap _, _ :: _, _, hp => by simp [compressedSub] at hp

/-- **A part with all the variables of the whole stands at its first variable.** -/
theorem vbAlong_eq_zero_of_count {c e : CExpr S} {p : List Step} (hp : compressedSub c p = some e)
    (hc : nVars c ≤ nVars e) : vbAlong c p = 0 := by
  have := vbAlong_add_le c p e hp; omega

end Along

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)} {U : ℕ × ℕ → Prop}
  {Δr : Disc Letter (Section14Composite.Piece P)} {kT kD : List PlusVarKey} {envT : ℕ → List PlusVarKey}
  {envD : ℕ → KeyParts}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1
local notation "𝐑" => Record.ReaderInv Cat K r leg cands ext extMap U Δr kT kD envT envD

section Follow

variable (Cat r)

/-- One cup placed in a disc: an entry of a map of the kinds has a moved entry reading the same map. -/
theorem insEL_loc_atom {F : Disc Letter (Section14Composite.Piece P)} {E' : List LetterEntry} (n : ℕ) (X : Word)
    (k : List Step × ℕ × LetterPart) {e₁ : LetterEntry} (he₁ : e₁ ∈ E') {m : ℕ} (hk : e₁.2.2.2.2 = .loc m)
    {a : Section14Composite.Piece P} (ha : (F.term (𝐊)).sub (e₁.1 ++ e₁.2.2.1) = some (.atom a)) :
    ∃ e' ∈ insEL (𝐊) isDiscL splitAtL cutAtL F n X k E', e'.2.2.2 = e₁.2.2.2 ∧
      ((F.insertCup (𝐊) n X).term (𝐊)).sub (e'.1 ++ e'.2.2.1) = some (.atom a) := by
  refine ⟨(Disc.insT (𝐊) F n X (e₁.1 ++ e₁.2.2.1), e₁.2.1, ([], e₁.2.2.2)), ?_, rfl, ?_⟩
  · refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨e₁, he₁, ?_⟩)
    unfold insEnt
    simp only [hk, isDiscL, Bool.false_eq_true, ite_false]
    split
    · simp [splitAtL]
    · simp
  · simpa using Disc.insT_atom (K := 𝐊) F n X _ a ha

/-- One cup placed in a construction: an entry of a map of the kinds has a moved entry reading the same map. -/
theorem bodyInsEL_loc_atom {B : Body Letter (Section14Composite.Piece P)} {E' : List LetterEntry} (n : ℕ) (X : Word)
    (k : List Step × ℕ × LetterPart) {e₁ : LetterEntry} (he₁ : e₁ ∈ E') {m : ℕ} (hk : e₁.2.2.2.2 = .loc m)
    {a : Section14Composite.Piece P} (ha : (B.term (𝐊)).sub (e₁.1 ++ e₁.2.2.1) = some (.atom a)) :
    ∃ e' ∈ bodyInsEL (𝐊) isDiscL splitAtL cutAtL B n X k E', e'.2.2.2 = e₁.2.2.2 ∧
      ((B.insertCup (𝐊) n X).term (𝐊)).sub (e'.1 ++ e'.2.2.1) = some (.atom a) := by
  refine ⟨(Body.insT (𝐊) B n X (e₁.1 ++ e₁.2.2.1), e₁.2.1, ([], e₁.2.2.2)), ?_, rfl, ?_⟩
  · refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨e₁, he₁, ?_⟩)
    unfold bodyInsEnt
    simp only [hk, isDiscL, Bool.false_eq_true, ite_false]
    split
    · simp [splitAtL]
    · simp
  · simpa using Body.insT_atom (K := 𝐊) B n X _ a ha

/-- **An entry of a map of the kinds follows the map through the cups placed later** in a disc. -/
theorem discInsE_loc_atom {d F : Disc Letter (Section14Composite.Piece P)} {E E' : List LetterEntry} {σ : ℕ → ℕ}
    (h : DiscInsE (𝐊) isDiscL splitAtL cutAtL d E F E' σ) {e : LetterEntry} (he : e ∈ E) {m : ℕ}
    (hk : e.2.2.2.2 = .loc m) {a : Section14Composite.Piece P} (ha : (d.term (𝐊)).sub (e.1 ++ e.2.2.1) = some (.atom a)) :
    ∃ e' ∈ E', e'.2.2.2 = e.2.2.2 ∧ (F.term (𝐊)).sub (e'.1 ++ e'.2.2.1) = some (.atom a) := by
  induction h with
  | refl => exact ⟨e, he, rfl, ha⟩
  | cup n X k _ _ _ _ ih =>
      obtain ⟨e₁, he₁, hk₁, ha₁⟩ := ih he
      obtain ⟨e', he', hk', ha'⟩ := insEL_loc_atom Cat r n X k he₁ (by rw [hk₁, hk]) ha₁
      exact ⟨e', he', hk'.trans hk₁, ha'⟩

/-- **An entry of a map of the kinds follows the map through the cups placed later** in a construction (C1). -/
theorem bodyInsE_loc_atom {b B : Body Letter (Section14Composite.Piece P)} {E E' : List LetterEntry} {σ : ℕ → ℕ}
    (h : BodyInsE (𝐊) isDiscL splitAtL cutAtL b E B E' σ) {e : LetterEntry} (he : e ∈ E) {m : ℕ}
    (hk : e.2.2.2.2 = .loc m) {a : Section14Composite.Piece P} (ha : (b.term (𝐊)).sub (e.1 ++ e.2.2.1) = some (.atom a)) :
    ∃ e' ∈ E', e'.2.2.2 = e.2.2.2 ∧ (B.term (𝐊)).sub (e'.1 ++ e'.2.2.1) = some (.atom a) := by
  induction h with
  | refl => exact ⟨e, he, rfl, ha⟩
  | cup n X k _ _ _ _ ih =>
      obtain ⟨e₁, he₁, hk₁, ha₁⟩ := ih he
      obtain ⟨e', he', hk', ha'⟩ := bodyInsEL_loc_atom Cat r n X k he₁ (by rw [hk₁, hk]) ha₁
      exact ⟨e', he', hk'.trans hk₁, ha'⟩

/-- **A map of the kinds of a construction stays at its path and first variable when a construction is appended.** -/
theorem body_append_atom : ∀ (b B : Body Letter (Section14Composite.Piece P)) (p : List Step)
    (a : Section14Composite.Piece P), (b.term (𝐊)).sub p = some (.atom a) →
    ((b.append B).term (𝐊)).sub p = some (.atom a) ∧
      vbAlong (flatten Cat r.program ((b.append B).term (𝐊))) p = vbAlong (flatten Cat r.program (b.term (𝐊))) p
  | .nil, B, p, a, h => by
      simp only [Body.term] at h
      exact absurd h (ident_sub_ne_atom [] a p)
  | .disc d rb, B, [], a, h => by simp [Body.term, Term.sub] at h
  | .disc d rb, B, .tens_l :: p, a, h => by
      simp only [Body.term, Term.sub] at h
      simp [Body.append, Body.term, Term.sub, h, flatten, vbAlong]
  | .disc d rb, B, .tens_r :: p, a, h => by
      simp only [Body.term, Term.sub] at h
      obtain ⟨h1, h2⟩ := body_append_atom rb B p a h
      simp only [Body.append, Body.term, Term.sub, flatten, vbAlong] at h1 h2 ⊢
      exact ⟨h1, by rw [h2]⟩
  | .disc d rb, B, .compL :: p, a, h => by simp [Body.term, Term.sub] at h
  | .disc d rb, B, .compR :: p, a, h => by simp [Body.term, Term.sub] at h
  | .leg w rb, B, [], a, h => by simp [Body.term, Term.sub] at h
  | .leg w rb, B, .tens_l :: p, a, h => by
      simp only [Body.term, Term.sub] at h
      exact absurd h (ident_sub_ne_atom w a p)
  | .leg w rb, B, .tens_r :: p, a, h => by
      simp only [Body.term, Term.sub] at h
      obtain ⟨h1, h2⟩ := body_append_atom rb B p a h
      simp only [Body.append, Body.term, Term.sub, flatten, vbAlong] at h1 h2 ⊢
      exact ⟨h1, by rw [h2]⟩
  | .leg w rb, B, .compL :: p, a, h => by simp [Body.term, Term.sub] at h
  | .leg w rb, B, .compR :: p, a, h => by simp [Body.term, Term.sub] at h

end Follow

/-- **The readers at a local tensor standing at a path of a part at a seat**: the local tensor `xAt i` at the path `q`
of a part `c'` standing at the path `Pth` of the disc of the root (its variables carrying the keys `ks` of the node), `c'`
having no more variables than the local tensor, and a root entry of the local tensor at `Pth ++ q`. -/
theorem Record.readerGoal_loc_at {i o iT vbT : ℕ} {Pth q : List Step} {c' : CExpr P.R.signature} {ks : List PlusVarKey}
    {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}
    (hext : ∀ base o tag args x y, extMap base o tag args x = some y → extCov o tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hP : PosAt (Record.plusD Cat K r) (Record.xAt Cat K r i) o iT vbT) (hT : Record.TSlice kT envT i vbT)
    (hcntT : (envT i).length = nVars (Record.xAt Cat K r i)) (hks : ks = envT i)
    (hc' : compressedSub (𝐜𝐃) Pth = some c')
    (hslice : ∀ iD vbD, PosAt (𝐜𝐃) c' (compressedBase (𝐜𝐃) Pth 0) iD vbD → KeysAt kD vbD ks)
    (hq : compressedSub c' q = some (Record.xAt Cat K r i)) (hcnt : nVars c' ≤ nVars (Record.xAt Cat K r i))
    {e0 : LetterEntry} (he0 : e0 ∈ 𝐄) (hpath : e0.1 ++ e0.2.2.1 = Pth ++ q)
    (hkind : e0.2.2.2 = (o, .loc (leafCount (Record.xAt Cat K r i)))) :
    Record.ReaderGoal Cat K r leg cands ext extMap U Δr kT kD i o vbT := by
  obtain ⟨iD, vbD, hpd⟩ := posAt_of_compressedSub hc'
  have hks' := hslice iD vbD hpd
  obtain ⟨iD', hpx⟩ := posAt_along q c' _ _ iD vbD hpd hq
  rw [vbAlong_eq_zero_of_count hq hcnt, Nat.add_zero] at hpx
  have hbase : compressedBase (𝐜𝐃) (e0.1 ++ e0.2.2.1) 0 = compressedBase c' q (compressedBase (𝐜𝐃) Pth 0) := by
    rw [hpath]; exact compressedBase_append_of _ _ _ _ _ hc'
  obtain ⟨p0, w0, q0, o0, k0⟩ := e0
  simp only [Prod.mk.injEq] at hkind
  obtain ⟨h1, h2⟩ := hkind
  subst o0 k0
  have hrk := readerKeys_loc (kT := kT) (kD := kD) hext hap he0 hbase hP hpx (fun m hm => by
    have h1 := hks' m (by rw [hks, hcntT]; exact hm)
    have h2 := hT m (by rw [hcntT]; exact hm)
    rw [h1, hks, ← h2])
  intro x v hU hv
  have hb := varLetters_bounds_gen _ vbT o x v hv
  exact hrk x v ⟨hb.1, hb.2.1⟩ (varLetters_posAt hP _ hv)

/-- **The step of a fixed node**: its parts those of its local tensor `xAt i` with the legs `U'`, `V'`, its letter
entries those of the local tensor in its three parts, the keys of the node those of its three parts and as many as its
variables, and at every seat the part with as many variables as its keys. -/
theorem Record.readerInv_fixedShape {i o : ℕ} {U' V' : Word} {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}
    (hext : ∀ base o tag args x y, extMap base o tag args x = some y → extCov o tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hparts : Record.partsAt' Cat leg cands K r i = localParts (Record.xAt Cat K r i) U' V')
    (hE : Record.letterEs' Cat K r leg cands ext i o =
      ([partL [Step.compL] o (.loc (leafCount (Record.xAt Cat K r i)))],
        [partL [Step.tens_l, Step.compL] o (.loc (leafCount (Record.xAt Cat K r i)))],
        [partL [] o (.loc (leafCount (Record.xAt Cat K r i)))]))
    (hcntT : (envT i).length = nVars (Record.xAt Cat K r i))
    (hkeq : (envD i).disc = envT i ∧ (envD i).body = envT i ∧ (envD i).port = envT i)
    (hcntF : ∀ Pth F σ E', Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E' →
      nVars (flatten Cat r.program (F.term (𝐊))) = (envD i).disc.length)
    (hcntB : ∀ Pth Bimg Bpost σ E', Record.DLinkBody Cat K r leg cands ext Δr i o Pth Bimg Bpost σ E' →
      nVars (flatten Cat r.program (Bimg.term (𝐊))) = (envD i).body.length) :
    𝐑 i o := by
  refine Record.readerInv_of_goal fun iT vbT hP hT hs => ?_
  rcases hs with ⟨Pth, F, σ, E', hl, hd⟩ | ⟨Pth, Bi, Bp, σ, E', hl, hd⟩ | ⟨Pth, t, hl, hd⟩
  · -- a seat of the disc
    have hcF := hcntF Pth F σ E' hl
    obtain ⟨Δ, hΔ, hfam, hh, hroot⟩ := hl
    rw [hparts] at hΔ
    simp only [localParts, Option.some.injEq] at hΔ
    subst hΔ
    rw [hE] at hh
    obtain ⟨e', he', hk', ha'⟩ := discInsE_loc_atom Cat r hh (List.mem_singleton_self _) rfl
      (a := localPiece (Record.xAt Cat K r i) U' V') (by simp [partL, Disc.term, Term.sub])
    obtain ⟨e0, he0, hp0, -, hk0⟩ := hroot e' he'
    have hc' : compressedSub (𝐜𝐃) Pth = some (flatten Cat r.program (F.term (𝐊))) :=
      compressedSub_flatten (FamDiscAt.sub hfam)
    have hq : compressedSub (flatten Cat r.program (F.term (𝐊))) (e'.1 ++ e'.2.2.1) = some (Record.xAt Cat K r i) := by
      simpa [flatten, localPiece] using compressedSub_flatten (Cat := Cat) (ws := r.program) ha'
    exact Record.readerGoal_loc_at (ks := (envD i).disc) hext hap hP hT hcntT hkeq.1 hc' hd hq
      (by rw [hcF, hkeq.1, hcntT]) he0 hp0 (by rw [hk0, hk']; rfl)
  · -- a seat of the construction
    have hcB := hcntB Pth Bi Bp σ E' hl
    have hc' := Record.dLinkBody_sub hl
    obtain ⟨b, hb, -, hh, hroot⟩ := hl
    rw [hparts] at hb
    simp only [localParts, Option.some.injEq] at hb
    subst hb
    rw [hE] at hh
    obtain ⟨e', he', hk', ha'⟩ := bodyInsE_loc_atom Cat r hh (List.mem_singleton_self _) rfl
      (a := localPiece (Record.xAt Cat K r i) U' V') (by simp [partL, Body.term, Disc.term, Term.sub])
    obtain ⟨e0, he0, hp0, -, hk0⟩ := hroot e' he'
    obtain ⟨ha2, hv2⟩ := body_append_atom Cat r Bi Bp _ _ ha'
    have hq : compressedSub (flatten Cat r.program ((Bi.append Bp).term (𝐊))) (e'.1 ++ e'.2.2.1) =
        some (Record.xAt Cat K r i) := by
      simpa [flatten, localPiece] using compressedSub_flatten (Cat := Cat) (ws := r.program) ha2
    have hq1 : compressedSub (flatten Cat r.program (Bi.term (𝐊))) (e'.1 ++ e'.2.2.1) = some (Record.xAt Cat K r i) := by
      simpa [flatten, localPiece] using compressedSub_flatten (Cat := Cat) (ws := r.program) ha'
    have hz : vbAlong (flatten Cat r.program ((Bi.append Bp).term (𝐊))) (e'.1 ++ e'.2.2.1) = 0 := by
      rw [hv2]; exact vbAlong_eq_zero_of_count hq1 (by rw [hcB, hkeq.2.1, hcntT])
    obtain ⟨iD, vbD, hpd⟩ := posAt_of_compressedSub hc'
    have hks' := hd iD vbD hpd
    obtain ⟨iD', hpx⟩ := posAt_along (e'.1 ++ e'.2.2.1) _ _ _ iD vbD hpd hq
    rw [hz, Nat.add_zero] at hpx
    have hbase : compressedBase (𝐜𝐃) (e0.1 ++ e0.2.2.1) 0 =
        compressedBase (flatten Cat r.program ((Bi.append Bp).term (𝐊))) (e'.1 ++ e'.2.2.1)
          (compressedBase (𝐜𝐃) Pth 0) := by
      rw [hp0]; exact compressedBase_append_of _ _ _ _ _ hc'
    have hkind : e0.2.2.2 = (o, .loc (leafCount (Record.xAt Cat K r i))) := by rw [hk0, hk']; rfl
    obtain ⟨p0, w0, q0, o0, k0⟩ := e0
    simp only [Prod.mk.injEq] at hkind
    obtain ⟨h1, h2⟩ := hkind
    subst o0 k0
    have hrk := readerKeys_loc (kT := kT) (kD := kD) hext hap he0 hbase hP hpx (fun m hm => by
      have h1 := hks' m (by rw [hkeq.2.1, hcntT]; exact hm)
      have h2 := hT m (by rw [hcntT]; exact hm)
      rw [h1, hkeq.2.1, ← h2])
    intro x v hU hv
    have hb := varLetters_bounds_gen _ vbT o x v hv
    exact hrk x v ⟨hb.1, hb.2.1⟩ (varLetters_posAt hP _ hv)
  · -- a seat of the local tensor in the port
    obtain ⟨ht, hkept, hroot⟩ := hl
    rw [hparts] at ht
    simp only [localParts, Option.some.injEq] at ht
    subst ht
    rw [hE] at hroot
    obtain ⟨e0, he0, hp0, -, hk0⟩ := hroot _ (List.mem_singleton_self _)
    have hc' : compressedSub (𝐜𝐃) Pth = some (Record.xAt Cat K r i) := by
      simpa [flatten, localPiece] using compressedSub_flatten (Cat := Cat) (ws := r.program) (KeptAt.sub hkept)
    exact Record.readerGoal_loc_at (q := []) (ks := (envD i).port) hext hap hP hT hcntT hkeq.2.2 hc'
      (fun iD vbD h => hd iD vbD (by simpa [flatten, localPiece] using h))
      (by simp [compressedSub]) le_rfl he0 (by simpa [partL] using hp0) (by rw [hk0]; rfl)

end SymPlGH.Paper.Section14Record
