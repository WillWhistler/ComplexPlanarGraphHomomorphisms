module

public import SymPlGH.Paper.Section14PlusWrapOwnLift
public import SymPlGH.Paper.Section14PlusKeyFacts

/-! Recovering the lift of a station from a row of its cup. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Decision.Even.Exist SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} {dimE : ℕ → ℕ}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐊" => plusKinds Cat ws
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐀" => Section14Composite.Piece P
local notation "𝐅" => (fun w : Word => wordPerm T.σ (w.map P.X.letterOf))
local notation "𝐨" => (fun a : Term Letter 𝐀 => outPC T P.X 𝐖 (flatten Cat ws a))


/-- At any position of the term, the right lift is its path offset times
the original lift. -/
theorem tLift_termStepLift {W A : Type} (K : Kinds W A) {n : ℕ} (σ : Fin n → H)
    (idx : W → Fin n) {t t' : Term W A} {p : List Step} (hp : t.sub p = some t') (l : H) :
    tLift (fun a => wordPerm σ ((a.tgt K).map idx)) t p l = pathOffset (termStepLift K σ idx t) p * l := by
  induction p generalizing t l with
  | nil => rw [pathOffset_nil, one_mul, tLift_nil]
  | cons st p ih =>
    cases t with
    | atom a => cases st <;> simp [Term.sub] at hp
    | ident w => cases st <;> simp [Term.sub] at hp
    | comp f g =>
      cases st with
      | compL =>
        rw [pathOffset_termStepLift_cons K σ idx (t₁ := f) (by simp [Term.sub]), mul_assoc, tLift]
        simpa [termStepLift] using ih (t := f) hp l
      | compR =>
        rw [pathOffset_termStepLift_cons K σ idx (t₁ := g) (by simp [Term.sub]), mul_assoc, tLift]
        simpa [termStepLift] using ih (t := g) hp l
      | _ => simp [Term.sub] at hp
    | tensor f g =>
      cases st with
      | tens_l =>
        rw [pathOffset_termStepLift_cons K σ idx (t₁ := f) (by simp [Term.sub]), mul_assoc, tLift]
        simpa [termStepLift, Term.sub, permLift] using ih (t := f) hp (permLift (wordPerm σ ((g.tgt K).map idx)) l)
      | tens_r =>
        rw [pathOffset_termStepLift_cons K σ idx (t₁ := g) (by simp [Term.sub]), mul_assoc, tLift]
        simpa [termStepLift] using ih (t := g) hp l
      | _ => simp [Term.sub] at hp

theorem bandRow_station_eq (h : PieceHyps Cat ws dimE)
    {Δ : Disc Letter 𝐀} (hv : Δ.Valid 𝐊) (hd : PartsDen Cat ws (Δ.term 𝐊))
    {Y : Word} {da : Disc Letter 𝐀} {p : List Step}
    (hf : (Disc.wrap [] Y (.ident Y) da, p) ∈ Δ.family) :
    tLift 𝐨 (Δ.term 𝐊) (p ++ [Step.compL, Step.tens_r]) (1 : H) =
      pathOffset (termStepLift 𝐊 T.σ P.X.letterOf (Δ.term 𝐊)) p := by
  rw [tLift_at_tgt h (Disc.term_typed 𝐊 Δ hv).1 hd,
    tLift_termStepLift 𝐊 T.σ P.X.letterOf (BCup.of_family Δ hf).sub, mul_one,
    show p ++ [Step.compL, Step.tens_r] = (p ++ [Step.compL]) ++ [Step.tens_r] by simp,
    pathOffset_append, pathOffset_append]
  simp [termStepLift]

/-- Alignment of the band at a wrap recovers its own cup occurrence and
the lift of the station, without dependence on a letter index. -/
theorem BandRowLift.at_wrap {K : RecordKit} {r : Record}
    {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
    {F : ℕ → ℕ → H → Prop} (h : PieceHyps Cat r.program dimE)
    (hshape : ExprsTgtShape r.exprs)
    {u o : ℕ} {Δ : Disc Letter 𝐀}
    (hΔ : Record.discAt' Cat leg cands K r u = some Δ)
    (hal : ∀ c ∈ (Record.bandRows Cat K r leg cands u o).1,
      BandKeyAlong Cat K r (Record.wrapEs' Cat K r leg cands u o).1 c)
    {Y : Word} {da : Disc Letter 𝐀} {p : List Step}
    (hf : (Disc.wrap [] Y (.ident Y) da, p) ∈ Δ.family) {k : OccKey}
    (hk : discKeyAt (Record.wrapKeys' Cat K r leg cands u o) p = some k)
    (hv : Δ.Valid (plusKinds Cat r.program)) (hd : PartsDen Cat r.program (Δ.term (plusKinds Cat r.program)))
    (hl : BandRowLift Cat r.program T F (Δ.term (plusKinds Cat r.program))
      (Record.bandRows Cat K r leg cands u o).1 1) :
    F (Record.occOf Cat K r k.2).leaf ((Record.occOf Cat K r k.2).port + (Record.occOf Cat K r k.2).off)
      (pathOffset (termStepLift (plusKinds Cat r.program) T.σ P.X.letterOf (Δ.term (plusKinds Cat r.program))) p) := by
  let Q := p ++ [Step.compL, Step.tens_r]
  let rows := (Record.bandRows Cat K r leg cands u o).1
  obtain ⟨c₀, hc₀, hcQ⟩ := (Record.bandRows_complete Cat K r leg cands hshape u o).1 Δ hΔ Q Y (BCup.of_family Δ hf)
  have hfind : (rows.find? fun c => decide (c.1 = Q)).isSome := by
    rw [List.find?_isSome]; exact ⟨c₀, hc₀, by simp [hcQ]⟩
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hfind
  have hQ : c.1 = Q := by simpa using List.find?_some hc
  obtain ⟨e, he, hpath, heq⟩ := hal c (List.mem_of_find?_eq_some hc)
  have hp : e.1 = p := by
    rcases hpath with hpath | hpath
    · have hne := famSized_no_tens_r ((Record.wrapEs'_cover Cat K r leg cands u o).1 Δ hΔ)
        ((Record.wrapEs'_size Cat K r leg cands u o).1 Δ hΔ) he (p ++ [Step.compL])
      apply False.elim
      apply hne
      rw [← hpath, hQ, List.append_assoc]
      rfl
    · exact List.append_cancel_right (hpath.symm.trans hQ)
  obtain ⟨⟨p',k'⟩, hfind', hkey⟩ := Option.map_eq_some_iff.mp hk
  have hp' : p' = p := by simpa using List.find?_some hfind'
  change k' = k at hkey
  subst p' k'
  obtain ⟨a, ha, -, heka⟩ := (Record.mem_wrapKeys' Cat K r leg cands).mp (List.mem_of_find?_eq_some hfind')
  have hae : e = a := List.inj_on_of_nodup_map (Record.wrapEs'_nodup Cat K r leg cands hΔ) he ha
    (hp.trans (congrArg Prod.fst heka).symm)
  have hek : e.2.2 = k := hae.symm ▸ congrArg Prod.snd heka
  rw [hek] at heq
  have hr := hl c (List.mem_of_find?_eq_some hc)
  rw [hQ] at hr
  unfold Q at hr
  rw [bandRow_station_eq h hv hd hf] at hr
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj (show ((Record.occOf Cat K r k.2).leaf,
      (Record.occOf Cat K r k.2).port + (Record.occOf Cat K r k.2).off) = (c.2.2.1, bandSt c) from heq)
  rw [e₁,e₂]
  exact hr

end SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Record
