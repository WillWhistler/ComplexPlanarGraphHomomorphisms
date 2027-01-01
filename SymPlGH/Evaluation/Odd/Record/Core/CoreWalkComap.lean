module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegAssembly
public import SymPlGH.Evaluation.Odd.Record.Row.RowVisitComap

/-!
# The walk of the island cores read on another index of the tuples

Lemma 14.37, Lemma 14.36 (the readings of the island cores on the tuples of the variables of the
text, read on the tuples of the record through the codes). The walk of the cores on tuples `z` read on tuples `z'`
through a map `φ` (`CoreWalk.comap`, `CoreEval.comap`, `CoreVisit.comap`) has the visits of the walk on `z` read through
`φ`: the reached visits on `z'` are exactly those reached on `z` read through `φ` (`CoreReachedAt.comap`,
`CoreReachedAt.exists_comap`), so the places and the shapes of the readings of a core pass to `z'` with the domain, the
turn tuples and the labels precomposed with `φ` (`CoreReadPlaces.comap`, `CoreReadShapes.comap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct (CExpr)
open EvenProg (rootAt)

section Comap

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n}
  {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {Z Z' : Type}
  (Wk : CoreWalk R S H d mv Z) (φ : Z' → Z)

/-- **The walk of the cores read on the tuples of `Z'` through `φ`.** -/
def CoreWalk.comap : CoreWalk R S H d mv Z' :=
  ⟨Wk.code, Wk.act, Wk.inProgram, Wk.outP, Wk.ws, fun z' => Wk.AL (φ z'), fun z' => Wk.HoutL (φ z')⟩

/-- **A visit of the walk of the cores read on the tuples of `Z'` through `φ`.** -/
def CoreVisit.comap (v : CoreVisit.Of Wk) : CoreVisit.Of (Wk.comap φ) :=
  ⟨v.row.comap φ, v.s, fun z' => v.tw (φ z'), fun z' => v.sv (φ z')⟩

variable {laws : R.Laws} {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ]
  {val : Λ →* L.Kˣ}

/-- **The probe evaluator of the cores read on the tuples of `Z'` through `φ`.** -/
def CoreEval.comap (Ev : CoreEval Wk M hsize Λ val) : CoreEval (Wk.comap φ) M hsize Λ val :=
  ⟨Ev.P, Ev.isLocal, Ev.isStripP, fun z' => Ev.LH (φ z'), fun z' => Ev.SH (φ z'), fun z' => Ev.PH (φ z')⟩

end Comap

section Reached

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q N' q' : ℕ}
  (Wk : CoreWalk R S H d mv (Fin N → Fin q)) (Ev : CoreEval Wk M hsize Λ val)
  (φ : (Fin N' → Fin q') → Fin N → Fin q) (leafL : ℕ → Bool) (nC : ℕ) (carries : Fin S.coupons → Bool)

/-- A visit with its first token and its first definition, read through `φ`. -/
abbrev CoreVisit.comapAt (p : CoreVisit.Of Wk × ℕ × ℕ) : CoreVisit.Of (Wk.comap φ) × ℕ × ℕ :=
  (CoreVisit.comap Wk φ p.1, p.2.1, p.2.2)

/-- **The visits reached on the tuples of the walk, read through `φ`, are reached on the tuples of `Z'`.** -/
theorem CoreReachedAt.comap {p₀ p : CoreVisit.Of Wk × ℕ × ℕ} (h : CoreReachedAt Wk Ev leafL nC carries p₀ p) :
    CoreReachedAt (Wk.comap φ) (Ev.comap Wk φ) leafL nC carries (CoreVisit.comapAt Wk φ p₀)
      (CoreVisit.comapAt Wk φ p) := by
  unfold CoreReachedAt at h ⊢
  induction h with
  | root => exact WalkVisits.root
  | compL _ hn hi ih => exact WalkVisits.compL ih hn hi
  | compR _ hn hi ih => exact WalkVisits.compR ih hn hi
  | tensorL _ hn ih => exact WalkVisits.tensorL ih hn
  | tensorR _ hn ih => exact WalkVisits.tensorR ih hn

/-- **Every visit reached on the tuples of `Z'` from a root read through `φ` is a visit reached on the tuples of the
walk, read through `φ`.** -/
theorem CoreReachedAt.exists_comap {p₀ : CoreVisit.Of Wk × ℕ × ℕ} {p' : CoreVisit.Of (Wk.comap φ) × ℕ × ℕ}
    (h : CoreReachedAt (Wk.comap φ) (Ev.comap Wk φ) leafL nC carries (CoreVisit.comapAt Wk φ p₀) p') :
    ∃ p, CoreReachedAt Wk Ev leafL nC carries p₀ p ∧ p' = CoreVisit.comapAt Wk φ p := by
  unfold CoreReachedAt at h
  induction h with
  | root => exact ⟨p₀, WalkVisits.root, rfl⟩
  | compL _ hn hi ih =>
      obtain ⟨p, hp, rfl⟩ := ih
      exact ⟨_, WalkVisits.compL hp hn hi, rfl⟩
  | compR _ hn hi ih =>
      obtain ⟨p, hp, rfl⟩ := ih
      exact ⟨_, WalkVisits.compR hp hn hi, rfl⟩
  | tensorL _ hn ih =>
      obtain ⟨p, hp, rfl⟩ := ih
      exact ⟨_, WalkVisits.tensorL hp hn, rfl⟩
  | tensorR _ hn ih =>
      obtain ⟨p, hp, rfl⟩ := ih
      exact ⟨_, WalkVisits.tensorR hp hn, rfl⟩

end Reached

section Readings

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q N' q' : ℕ}
  {Wk : CoreWalk R S H d mv (Fin N → Fin q)} {Ev : CoreEval Wk M hsize Λ val}
  {ok : H → Fin M.blocks → Prop} {D : (Fin N → Fin q) → Prop} {localL stripL leafL : ℕ → Bool} {nC : ℕ}
  {carries : Fin S.coupons → Bool} {turnsL turnsProgram : CExpr S → ℕ → H → (Fin N → Fin q) → List (Fin d)}
  (φ : (Fin N' → Fin q') → Fin N → Fin q)

/-- **The label of the directions of a visit read through `φ` is the label at the image of the tuple.** -/
theorem dirLabel_comap (w : CoreVisit.Of Wk) (col : Fin M.blocks) (z' : Fin N' → Fin q') :
    dirLabel (Wk.comap φ) (Ev.comap Wk φ) (CoreVisit.comap Wk φ w) col z' = dirLabel Wk Ev w col (φ z') := by
  have he : CoreVisit.entryOf (Wk.comap φ) (Ev.comap Wk φ) (CoreVisit.comap Wk φ w) z' col =
      CoreVisit.entryOf Wk Ev w (φ z') col := rfl
  have ht : CoreVisit.topOf (Wk.comap φ) (CoreVisit.comap Wk φ w) z' = CoreVisit.topOf Wk w (φ z') := rfl
  unfold dirLabel
  rw [he, ht]
  generalize CoreVisit.entryOf Wk Ev w (φ z') col = e
  rcases e with _ | _ | ⟨g, r⟩ <;> rfl

/-- **The places of the readings of a core read through `φ`** (Lemma 14.36): the reached visits on the tuples of
`Z'` are those on the tuples of the walk read through `φ` (`CoreReachedAt.exists_comap`), and their values, entries
and labels of the directions at a tuple are those at its image. -/
theorem CoreReadPlaces.comap {Δ Θ : Type} {r Kmax Omax : ℕ} {ξ : ℕ → CoreShape Kmax Omax} {posR : ℕ → ℕ}
    {posD : ℕ → Fin M.blocks → ℕ} {tokOfBlock : ℕ → ℕ} {readL : List Δ} {valsR : Δ → List (Fin r)}
    {labR : Δ → (Fin N → Fin q) → Fin r} {dirL : List Θ} {labD : Θ → (Fin N → Fin q) → Fin r}
    {hdir : coreDirN Ev.P + 1 ≤ r} {p₀ : CoreVisit.Of Wk × ℕ × ℕ}
    (HP : CoreReadPlaces Wk Ev ok D localL stripL leafL nC carries turnsL turnsProgram ξ posR posD tokOfBlock readL valsR
      labR dirL labD hdir p₀) :
    CoreReadPlaces (Wk.comap φ) (Ev.comap Wk φ) ok (fun z' => D (φ z')) localL stripL leafL nC carries
      (fun c off ρ z' => turnsL c off ρ (φ z')) (fun c off ρ z' => turnsProgram c off ρ (φ z')) ξ posR posD tokOfBlock readL
      valsR (fun dsc z' => labR dsc (φ z')) dirL (fun dsc z' => labD dsc (φ z')) hdir
      (CoreVisit.comapAt Wk φ p₀) where
  hposLeaf w' tv st hR hk := by
    obtain ⟨⟨w, tv₀, st₀⟩, hp, he⟩ := CoreReachedAt.exists_comap Wk Ev φ leafL nC carries hR
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨dsc, h1, h2, h3⟩ := HP.hposLeaf w tv st hp hk
    exact ⟨dsc, h1, h2, fun z' hz' => h3 (φ z') hz'⟩
  hposLocal w' tv st f g hR hn hk := by
    obtain ⟨⟨w, tv₀, st₀⟩, hp, he⟩ := CoreReachedAt.exists_comap Wk Ev φ leafL nC carries hR
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨dsc, h1, h2, h3⟩ := HP.hposLocal w tv st f g hp hn hk
    exact ⟨dsc, h1, h2, fun z' hz' => h3 (φ z') hz'⟩
  hposD w' tv st f g hR hn hk col := by
    obtain ⟨⟨w, tv₀, st₀⟩, hp, he⟩ := CoreReachedAt.exists_comap Wk Ev φ leafL nC carries hR
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨dsc, h1, h2⟩ := HP.hposD w tv st f g hp hn hk col
    refine ⟨dsc, h1, fun z' hz' => ?_⟩
    rw [h2 (φ z') hz', dirLabel_comap]
    exact rfl

/-- **The shapes of the readings of a core read through `φ`** (Lemma 14.36): as `CoreReadPlaces.comap`, at the visit of
the core read through `φ`. -/
theorem CoreReadShapes.comap {Kmax Omax : ℕ} {ξ : ℕ → CoreShape Kmax Omax} {tokOfBlock : ℕ → ℕ}
    {v : CoreVisit.Of Wk} {cl U : CExpr S} {tq β : ℕ}
    (HS : CoreReadShapes Wk Ev D localL stripL leafL nC carries turnsL turnsProgram ξ tokOfBlock v cl U tq β) :
    CoreReadShapes (Wk.comap φ) (Ev.comap Wk φ) (fun z' => D (φ z')) localL stripL leafL nC carries
      (fun c off ρ z' => turnsL c off ρ (φ z')) (fun c off ρ z' => turnsProgram c off ρ (φ z')) ξ tokOfBlock
      (CoreVisit.comap Wk φ v) cl U tq β where
  hlenY z' hz' := HS.hlenY (φ z') hz'
  hshapeLeaf w' tv st hR hk := by
    obtain ⟨⟨w, tv₀, st₀⟩, hp, he⟩ :=
      CoreReachedAt.exists_comap Wk Ev φ leafL nC carries (p₀ := (CoreVisit.armCR Wk v cl U, tq, β)) hR
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨k, m, h1, h2⟩ := HS.hshapeLeaf w tv st hp hk
    exact ⟨k, m, h1, fun z' hz' => h2 (φ z') hz'⟩
  hshapeLocal w' tv st f g hR hn hk := by
    obtain ⟨⟨w, tv₀, st₀⟩, hp, he⟩ :=
      CoreReachedAt.exists_comap Wk Ev φ leafL nC carries (p₀ := (CoreVisit.armCR Wk v cl U, tq, β)) hR
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨k, h1, h2⟩ := HS.hshapeLocal w tv st f g hp hn hk
    exact ⟨k, h1, fun z' hz' => h2 (φ z') hz'⟩

end Readings

end SymPlGH.Evaluation.Odd.Record
