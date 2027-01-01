module
public import SymPlGH.Paper.Section14PlusLiftRotMap
public import SymPlGH.Paper.Section14CompositeRotationDiscSeamRel
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record
attribute [local instance] Classical.propDecidable
variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {X : CompressedExpansion P.R.signature} {H : Type} [Group H] {σ : Fin P.R.letters → H}
set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐅" d:max => flatten Cat r.program (Disc.term (𝐊) d)
local notation "𝐥" => Record.discLeg Cat K r

local notation "ΔP" => Disc Letter (Section14Composite.Piece P)

section Basic
variable {n : ℕ} {S : CouponSignature n}
def rotDCtx (A : CompressedExpansion S) (ws : WordProgram) (π : Fin n → H) (y : CExpr S) : List H :=
  (CExpr.cctx A ws y).map (wordPerm π)

variable {A : CompressedExpansion S} {ws : WordProgram} {π : Fin n → H}
theorem rotDCtx_length (y : CExpr S) : (rotDCtx A ws π y).length = plusVarCount y := by
  simp [rotDCtx, length_cctx]

theorem rotDCtx_empty {y : CExpr S} (h : plusVarCount y = 0) : rotDCtx A ws π y = [] :=
  List.length_eq_zero_iff.mp ((rotDCtx_length _).trans h)

theorem rotDCtx_comp (y z : CExpr S) :
    rotDCtx A ws π (.comp y z) = rotDCtx A ws π y ++ rotDCtx A ws π z := by
  simp [rotDCtx, CExpr.cctx]

theorem rotDCtx_tensor (y z : CExpr S) :
    rotDCtx A ws π (.tensor y z) =
      (rotDCtx A ws π y).map (wordPerm π (CExpr.ctgt A ws z) * ·) ++ rotDCtx A ws π z := by
  simp [rotDCtx, CExpr.cctx, List.map_map, Function.comp_def, wordPerm_append]

theorem rotDCtx_get {y : CExpr S} {m : ℕ} {g : H} (h : (rotDCtx A ws π y)[m]? = some g) :
    wordPerm π ((CExpr.cctx A ws y).getD m []) = g := by
  simp only [rotDCtx, List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨xs, hx, rfl⟩ := h
  simp [List.getD, hx]

end Basic

local notation "𝐂" => rotDCtx X (𝐖) σ

theorem rotDCtx_idPorts (ps : List (ℕ × Bool)) :
    𝐂 (Cat.idPorts r.program ps) = [] := rotDCtx_empty (pvc_idPorts ps)

theorem rotDCtx_local (q : Word) (l : Term Letter (Section14Composite.Piece P)) (Δ : ΔP) :
    𝐂 (𝐅 (.local q (some l) (.disc Δ .nil))) = 𝐂 (flatten Cat r.program l) ++ 𝐂 (𝐅 Δ) := by
  change 𝐂 (.comp _ (.tensor (𝐅 Δ) (Cat.idPorts r.program []))) = _
  rw [rotDCtx_comp, rotDCtx_tensor, ctgt_idPorts_nil, rotDCtx_idPorts]
  simp [wordPerm]

theorem rotDCtx_rotWrap (hpws : ∀ ps, Cat.Listed (Cat.pws r.program ps)) (oR oL : Option (RotSide P))
    (q : ℕ × Bool) (Δ : ΔP) :
    𝐂 (𝐅 (rotWrap Cat r.program oR oL q Δ)) =
      (𝐂 (𝐅 Δ)).map (wordPerm σ ((WordNode.dualWord (Cat.pws r.program [q])).map X.letterOf) * ·) := by
  have hL : Cat.Listed (WordNode.dualWord (Cat.pws r.program [q])) := by
    have := hpws (dualPorts [q]); rwa [pws_dualPorts_eq] at this
  have hchi : plusVarCount (flatten Cat r.program (rotChi Cat r.program oR oL q)) = 0 := by
    rw [plusVarCount_eq_length, leaves_rotChi]; rfl
  simp only [rotWrap, Disc.term, flatten, rotDCtx_comp, rotDCtx_tensor, rotDCtx_idPorts,
    rotDCtx_empty hchi,  List.map_nil,
    List.nil_append, List.append_nil]
  rw [dualStr_eq, ctgt_idPorts_leafPorts hL]
  simp only [plusKinds, rotDCtx_empty (pvc_cupPorts _), List.nil_append]

theorem rotDCtx_wrapOcc_incl {i tR tL j k ji : ℕ} (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k) (hji : ji < 2)
    (kx : Fin P.R.signature.coupons) (b₀ : Letter) (v : Word) :
    𝐂 (Cat.wrapOcc r.program (𝐥 i ji) kx [b₀] v) = [1,1] := by
  have hl := discLeg_rotMap Cat K r hi
  have e1 := leaves_readsAt_nil Cat r (𝐥 i ji) 1 v (fun o c ho => by
    rw [hl, ite_eq_right (by omega)]; rfl)
  have hv : plusVarCount (Cat.readsAt r.program (𝐥 i ji) 1 v) = 0 := by
    rw [plusVarCount_eq_length, e1]; rfl
  have h0 : 𝐥 i ji 0 b₀ = .read (P.X.letterOf b₀) := by rw [hl, ite_eq_left ⟨hji, rfl⟩]
  simp only [PlusCatalogue.wrapOcc, rotDCtx_comp, List.length_cons, List.length_nil, Nat.zero_add, rotDCtx_empty hv]
  simp only [PlusCatalogue.readsAt, rotDCtx_tensor, h0]
  rw [show CExpr.identity (S := P.R.signature) (Cat.emptyAddr r.program, false) = Cat.idPorts r.program [] from rfl,
    ctgt_idPorts_nil, rotDCtx_idPorts]
  simp [rotDCtx, CExpr.cctx, wordPerm]

theorem rotDCtx_wrapOcc_adj {i tR tL j k ja : ℕ} (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k) (hja : 2 ≤ ja)
    (ky : Fin P.R.signature.coupons) (u v : Word) :
    𝐂 (Cat.wrapOcc r.program (𝐥 i ja) ky u v) = [1] := by
  have hl := discLeg_rotMap Cat K r hi
  have z : ∀ off w, plusVarCount (Cat.readsAt r.program (𝐥 i ja) off w) = 0 := by
    intro off w
    rw [plusVarCount_eq_length, leaves_readsAt_nil Cat r (𝐥 i ja) off w (fun o c _ => by
      rw [hl, ite_eq_right (by omega)]; rfl)]
    rfl
  simp only [PlusCatalogue.wrapOcc, rotDCtx_comp, rotDCtx_empty (z _ _), List.nil_append, List.append_nil]
  rfl

theorem rotDCtx_R (q w : Word) (a : Section14Composite.Piece P) (Δ : ΔP)
    (hw : Cat.Listed w) (hs : wordPerm σ (w.map X.letterOf) = 1) :
    𝐂 (𝐅 (.local q (some (.tensor (.atom a) (.ident w))) (.disc Δ .nil))) =
      𝐂 a.expr ++ 𝐂 (𝐅 Δ) := by
  rw [rotDCtx_local]
  simp only [flatten, rotDCtx_tensor, ctgt_idPorts_leafPorts hw, hs, rotDCtx_idPorts,
    one_mul, List.append_nil]
  exact congrArg (· ++ 𝐂 (𝐅 Δ)) (show List.map (fun x => x) (𝐂 a.expr) = 𝐂 a.expr from List.map_id _)

theorem rotDCtx_L (q w : Word) (a : Section14Composite.Piece P) (Δ : ΔP) :
    𝐂 (𝐅 (.local q (some (.tensor (.ident w) (.atom a))) (.disc Δ .nil))) =
      𝐂 a.expr ++ 𝐂 (𝐅 Δ) := by
  rw [rotDCtx_local]
  simp only [flatten, rotDCtx_tensor, rotDCtx_idPorts, List.map_nil, List.nil_append]

theorem rotDCtx_seamSide {cands : Bool → List Letter} {i tR tL j k ji ja : ℕ}
    (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k) (hji : ji < 2) (hja : 2 ≤ ja) (m : ℕ)
    (D : List (ℕ × Bool)) {o x : Option (RotSide P)}
    (h : seamSide Cat r.program 𝐥 cands i ji ja m D o = some x) :
    match x with
    | none => o.isSome = false
    | some sp => o.isSome = true ∧ 𝐂 sp.adj.expr = [1] ∧ 𝐂 sp.incl.expr = [1,1] := by
  cases o with
  | none =>
      simp only [seamSide, Option.some.injEq] at h
      subst h
      rfl
  | some sp =>
      simp only [seamSide, Option.map_eq_some_iff] at h
      obtain ⟨p, hp, rfl⟩ := h
      unfold seamAt at hp
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hp
      obtain ⟨c, hc, a, ha, e, he, rfl⟩ := hp
      obtain ⟨kA, -, rfl⟩ := Option.map_eq_some_iff.mp ha
      obtain ⟨kI, -, rfl⟩ := Option.map_eq_some_iff.mp he
      have hcw := (seamWire_spec Cat hc).1.1
      simp only [hcw]
      exact ⟨rfl, rotDCtx_wrapOcc_adj hi hja _ _ _, rotDCtx_wrapOcc_incl hi hji _ _ _⟩

theorem rotDCtx_seamDisc {cands : Bool → List Letter} {i tR tL j k : ℕ}
    (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k)
    {oR oL xR xL : Option (RotSide P)} {m : ℕ} {D : List (ℕ × Bool)}
    (hR : seamSide Cat r.program 𝐥 cands i 0 3 m D oR = some xR)
    (hL : seamSide Cat r.program 𝐥 cands i 1 2 m D oL = some xL)
    (hcol : wordPerm σ ((rotSideColours Cat oL).map X.letterOf) = 1)
    (Δ : ΔP) :
    𝐂 (𝐅 (seamDisc Cat oR oL (xR,xL) Δ)) =
      ((if oL.isSome then [1,1,1] else []) ++ (if oR.isSome then [1,1,1] else [])) ++ 𝐂 (𝐅 Δ) := by
  have eR := rotDCtx_seamSide (X := X) (σ := σ) hi (by decide) (by decide) m D hR
  have eL := rotDCtx_seamSide (X := X) (σ := σ) hi (by decide) (by decide) m D hL
  have er : 𝐂 (𝐅 (seamAdjR Cat oL xR (seamInclR Cat oL xR Δ))) =
      (if oR.isSome then [1,1,1] else []) ++ 𝐂 (𝐅 Δ) := by
    cases xR with
    | none => rw [show oR.isSome = false from eR]; rfl
    | some sp =>
      obtain ⟨eo, eadj, einc⟩ := eR
      have hw : Cat.Listed (rotSideColours Cat oL) := by cases oL <;> simp [rotSideColours, colourPair]
      simp only [seamAdjR, seamInclR, rotDCtx_R _ _ _ _ hw hcol, eadj, einc, eo]
      rfl
  simp only [seamDisc, List.append_assoc]
  cases xL with
  | none => rw [show oL.isSome = false from eL]; exact er
  | some sp =>
    obtain ⟨eo, eadj, einc⟩ := eL
    simp only [adjL, inclL, rotDCtx_L, eadj, einc, eo, er]
    rfl

end SymPlGH.Paper.Section14Record
