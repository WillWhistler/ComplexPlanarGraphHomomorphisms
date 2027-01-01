module

public import SymPlGH.Paper.Section14PlusDiscRotSidesNode
public import SymPlGH.Paper.Section14PlusRotKeys
public import SymPlGH.Paper.Section14PlusDiscNamesCorr

/-!
# The readers of the sides of the map of a rotated form in the expansion (Section 14.10, Lemma 14.47)

A side of the map of a rotated form that is a map `β` is, in the expansion, the transport past the dual ports `D` with
its current legs bent (`sideTE`); its only variables are the readers after the transports past the ports, and the
reader after the port `t` reads the current leaving that port, the image `sI t` of the segment `t` of the current of
the side. Listed in the order of the variables, the readers carry the keys `transFKeys` (the reader after the last port
first). So every reader of the layer of the sides (`layerE`) carries a key `.trans i s t` of a present side `s` and a
port `t` of `D`, and its letter has the image of the segment `t` of the current of that side (`layerE_readers`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

theorem length_transFKeys_reader (i : ℕ) (s : Bool) : ∀ off m : ℕ, (transFKeys i s off m).length = m
  | _, 0 => rfl
  | off, m + 1 => by simp [transFKeys, length_transFKeys_reader i s (off + 1) m]

theorem varKinds_length_transF : ∀ (D : List (ℕ × Bool)) (M : ℕ),
    (CExpr.varKinds (Cat.transF ws D M)).length = D.length
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: L, M => by
      have ih := varKinds_length_transF (b :: L) M
      simp only [PlusCatalogue.transF, PlusCatalogue.transB, CExpr.varKinds, varKinds_idPorts,
        List.length_append, List.length_nil, List.length_cons] at ih ⊢
      omega

theorem varLetters_idPorts_nil (l : List (ℕ × Bool)) (vb o : ℕ) :
    varLetters (Cat.idPorts ws l) vb o = [] := by
  rcases h : varLetters (Cat.idPorts ws l) vb o with _ | ⟨⟨x, v⟩, t⟩
  · rfl
  · have := varLetters_snd_range _ vb o x v (by rw [h]; exact List.mem_cons_self)
    rw [varKinds_idPorts] at this
    simp only [List.length_nil, Nat.add_zero] at this
    omega

variable {α : Type} (pI : ℕ → ℕ → α) (sI : ℕ → α)

/-- **The readers of the transport past a list of ports**: each carries the key `.trans i s (t + u)` of a port `u` of
the list (counted from `t`), at its position in the keys `transFKeys`, and its letter has the image `sI (t + u)`. -/
theorem transF_readers (i : ℕ) (s : Bool) :
    ∀ (D : List (ℕ × Bool)) (M t o vb : ℕ) (x : ℕ × ℕ) (v : ℕ), (x, v) ∈ varLetters (Cat.transF ws D M) vb o →
      ∃ u, u < D.length ∧ vb ≤ v ∧ (transFKeys i s t D.length)[v - vb]? = some (.trans i s (t + u)) ∧
        sideTfImg Cat ws pI sI D t o x = sI (t + u)
  | [], M, t, o, vb, x, v, h => by simp [PlusCatalogue.transF, varLetters] at h
  | [a], M, t, o, vb, x, v, h => by
      simp only [PlusCatalogue.transF, PlusCatalogue.transB, varLetters, nVars, CExpr.varKinds,
        List.length_nil, List.nil_append, List.append_nil, List.mem_singleton, leafCount] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      refine ⟨0, by simp, by omega, ?_, ?_⟩
      · simp [transFKeys]
      · simp [sideTfImg, sideTbImg]
  | a :: b :: L, M, t, o, vb, x, v, h => by
      simp only [PlusCatalogue.transF, varLetters, List.mem_append, varLetters_idPorts_nil,
        List.not_mem_nil, or_false] at h
      have hk : transFKeys i s t (a :: b :: L).length =
          transFKeys i s (t + 1) (b :: L).length ++ [.trans i s t] := by
        simp [transFKeys]
      rcases h with (h | h) | h
      · simp at h
      · have hvb : vb + nVars (CExpr.identity a : CExpr P.R.signature) = vb := by
          simp [nVars, CExpr.varKinds]
        rw [hvb] at h
        obtain ⟨u, hu, hle, hkey, himg⟩ := transF_readers i s (b :: L) M (t + 1) _ vb x v h
        have hb := varLetters_bounds_gen _ vb _ x v h
        rw [leafCount_transF] at hb
        have hlt : v - vb < (transFKeys i s (t + 1) (b :: L).length).length := by
          by_contra hc
          rw [List.getElem?_eq_none (by omega)] at hkey
          cases hkey
        refine ⟨u + 1, by simp; simpa using hu, hle, ?_, ?_⟩
        · rw [hk, List.getElem?_append_left hlt, hkey]; congr 2; omega
        · simp only [leafCount] at hb himg
          have h1 : ¬ x.1 = o := by omega
          have h2 : x.1 < o + 1 + sideTfLeaves (b :: L) := by omega
          simp only [sideTfImg, h1, h2, ↓reduceIte, himg]; congr 1; omega
      · simp only [PlusCatalogue.transB, varLetters, nVars, CExpr.varKinds, List.length_nil,
          List.nil_append, List.append_nil, List.mem_singleton, leafCount] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        have hn := varKinds_length_transF Cat ws (b :: L) M
        refine ⟨0, by simp, by omega, ?_, ?_⟩
        · rw [hk, List.getElem?_append_right (by rw [length_transFKeys_reader]; simp only [List.length_cons] at hn ⊢; omega)]
          simp [length_transFKeys_reader, hn]
        · rw [leafCount_transF]
          have h1 : ¬ o + (1 + sideTfLeaves (b :: L)) + 1 = o := by omega
          have h2 : ¬ o + (1 + sideTfLeaves (b :: L)) + 1 < o + 1 + sideTfLeaves (b :: L) := by omega
          have h3 : o + (1 + sideTfLeaves (b :: L)) + 1 < o + 4 + sideTfLeaves (b :: L) := by omega
          have h4 : ¬ o + (1 + sideTfLeaves (b :: L)) + 1 = o + 1 + sideTfLeaves (b :: L) := by omega
          have h5 : o + (1 + sideTfLeaves (b :: L)) + 1 = o + 1 + sideTfLeaves (b :: L) + 1 := by omega
          simp only [sideTfImg, sideTbImg]
          split_ifs
          rfl

theorem varKinds_length_sideTE {D : List (ℕ × Bool)} (N M : ℕ) :
    (CExpr.varKinds (sideTE Cat ws D N M)).length = D.length := by
  simp only [sideTE, CExpr.varKinds, varKinds_idPorts, List.length_append, List.length_nil,
    varKinds_length_transF]
  omega

/-- **The readers of a side written as a transport**: each carries the key `.trans i s u` of a port `u` of `D`, at its
position in `transFKeys`, and its letter has the image `sI u`. -/
theorem sideTE_readers (i : ℕ) (s : Bool) {D : List (ℕ × Bool)} (hD : D ≠ []) (N M o vb : ℕ) (x : ℕ × ℕ) (v : ℕ)
    (h : (x, v) ∈ varLetters (sideTE Cat ws D N M) vb o) :
    ∃ u, u < D.length ∧ vb ≤ v ∧ (transFKeys i s 0 D.length)[v - vb]? = some (.trans i s u) ∧
      sideImgT Cat (ws := ws) pI sI D o x = sI u := by
  have e : varLetters (sideTE Cat ws D N M) vb o =
      varLetters (Cat.transF ws D M) vb (o + (D.length + 2) + 1) := by
    simp only [sideTE, varLetters, varLetters_idPorts_nil, nVars, CExpr.varKinds, varKinds_idPorts,
      leafCount, leafCount_idPorts_ne Cat hD, List.nil_append, List.append_nil, List.length_nil, Nat.add_zero]
    congr 1
    omega
  rw [e] at h
  obtain ⟨u, hu, hle, hkey, himg⟩ := transF_readers Cat ws pI sI i s D M 0 _ vb x v h
  have hb := varLetters_bounds_gen _ vb _ x v h
  rw [leafCount_transF] at hb
  refine ⟨u, hu, hle, by simpa using hkey, ?_⟩
  rw [Nat.zero_add] at himg
  have h1 : ¬ x.1 = o := by omega
  have h2 : ¬ x.1 < o + 1 + D.length := by omega
  have h3 : ¬ x.1 = o + 1 + D.length := by omega
  have h4 : ¬ x.1 = o + (D.length + 2) := by omega
  have h5 : x.1 < o + (D.length + 2) + 1 + sideTfLeaves D := by omega
  simp only [sideImgT, h1, h2, h3, h4, h5, ↓reduceIte, himg]

/-- **The keys of the readers of a side given by its currents**: none at an identity, those of the transport at a
map. -/
def sideKeysO (i : ℕ) (s : Bool) (D : List (ℕ × Bool)) : Option (ℕ × ℕ) → List PlusVarKey
  | none => []
  | some _ => transFKeys i s 0 D.length

/-- **The keys of the readers of the layer of the sides**: the left side, then the right side. -/
def layerKeys (i : ℕ) (D : List (ℕ × Bool)) (sR sL : Option (ℕ × ℕ)) : List PlusVarKey :=
  sideKeysO i false D sL ++ sideKeysO i true D sR

theorem varKinds_length_sideEO (i : ℕ) (s : Bool) (D : List (ℕ × Bool)) :
    ∀ so : Option (ℕ × ℕ), (CExpr.varKinds (sideEO Cat ws D so)).length = (sideKeysO i s D so).length
  | none => by simp [sideEO, sideKeysO]
  | some (N, M) => by simp [sideEO, sideKeysO, varKinds_length_sideTE, length_transFKeys_reader]

/-- **The readers of a side given by its currents.** -/
theorem sideEO_readers (i : ℕ) (s : Bool) {D : List (ℕ × Bool)} (hD : D ≠ []) :
    ∀ (so : Option (ℕ × ℕ)) (o vb : ℕ) (x : ℕ × ℕ) (v : ℕ), (x, v) ∈ varLetters (sideEO Cat ws D so) vb o →
      ∃ u, u < D.length ∧ so.isSome ∧ vb ≤ v ∧ (sideKeysO i s D so)[v - vb]? = some (.trans i s u) ∧
        sideImgO Cat ws pI sI D o so x = sI u
  | none, o, vb, x, v, h => by simp [sideEO, varLetters_idPorts_nil] at h
  | some (N, M), o, vb, x, v, h => by
      obtain ⟨u, hu, hle, hkey, himg⟩ := sideTE_readers Cat ws pI sI i s hD N M o vb x v h
      exact ⟨u, hu, rfl, hle, hkey, himg⟩

/-- **The readers of the layer of the sides**: each carries the key `.trans i s u` of a present side `s` and a port `u`
of `D`, at its position in `layerKeys`, and its letter has the image of the segment `u` of the current of that side. -/
theorem layerE_readers (i : ℕ) {D : List (ℕ × Bool)} (hD : D ≠ []) (sR sL : Option (ℕ × ℕ)) (sIR sIL : ℕ → α)
    (o vb : ℕ) (x : ℕ × ℕ) (v : ℕ) (h : (x, v) ∈ varLetters (layerE Cat ws D sR sL) vb o) :
    ∃ s u, u < D.length ∧ (if s then sR else sL).isSome ∧ vb ≤ v ∧
      (layerKeys i D sR sL)[v - vb]? = some (.trans i s u) ∧
      layerImg Cat ws pI sIR sIL D sR sL o x = if s then sIR u else sIL u := by
  simp only [layerE, varLetters, List.mem_append, varLetters_idPorts_nil, List.not_mem_nil, false_or,
    or_false] at h
  rcases h with h | h
  · simp only [nVars, varKinds_idPorts, List.length_nil, Nat.add_zero] at h
    obtain ⟨u, hu, hs, hle, hkey, himg⟩ := sideEO_readers Cat ws pI sIL i false hD sL _ vb x v h
    have hb := varLetters_bounds_gen _ vb _ x v h
    have hlt : v - vb < (sideKeysO i false D sL).length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at hkey
      cases hkey
    refine ⟨false, u, hu, hs, hle, ?_, ?_⟩
    · rw [layerKeys, List.getElem?_append_left hlt, hkey]
    · have h1 : ¬ x.1 < o + leafCount (Cat.idPorts ws (srcPortsO Cat ws sR)) := by omega
      have h2 : x.1 < o + leafCount (CExpr.tensor (Cat.idPorts ws (srcPortsO Cat ws sR)) (sideEO Cat ws D sL)) := by
        simp only [leafCount]; omega
      simp only [layerImg, h1, h2, ↓reduceIte, himg, Bool.false_eq_true]
  · obtain ⟨u, hu, hs, hle, hkey, himg⟩ := sideEO_readers Cat ws pI sIR i true hD sR _ _ x v h
    have hb := varLetters_bounds_gen _ _ _ x v h
    have hn : nVars (CExpr.tensor (Cat.idPorts ws (srcPortsO Cat ws sR)) (sideEO Cat ws D sL)) =
        (sideKeysO i false D sL).length := by
      simp only [nVars, CExpr.varKinds, varKinds_idPorts, List.nil_append, varKinds_length_sideEO Cat ws i false]
    rw [hn] at hle hkey
    refine ⟨true, u, hu, hs, by omega, ?_, ?_⟩
    · rw [layerKeys, List.getElem?_append_right (by omega)]
      rw [show v - vb - (sideKeysO i false D sL).length = v - (vb + (sideKeysO i false D sL).length) by omega]
      exact hkey
    · simp only [leafCount] at hb himg ⊢
      have h1 : ¬ x.1 < o + leafCount (Cat.idPorts ws (srcPortsO Cat ws sR)) := by omega
      have h2 : ¬ x.1 < o + (leafCount (Cat.idPorts ws (srcPortsO Cat ws sR)) + leafCount (sideEO Cat ws D sL)) := by
        omega
      have h3 : x.1 < o + (leafCount (Cat.idPorts ws (srcPortsO Cat ws sR)) + leafCount (sideEO Cat ws D sL)) +
          leafCount (sideEO Cat ws D sR) := by omega
      simp only [layerImg, leafCount, h1, h2, h3, ↓reduceIte, himg]

/-- **The layer of the sides has as many variables as its keys.** -/
theorem varKinds_length_layerE (i : ℕ) (D : List (ℕ × Bool)) (sR sL : Option (ℕ × ℕ)) :
    (CExpr.varKinds (layerE Cat ws D sR sL)).length = (layerKeys i D sR sL).length := by
  simp only [layerE, CExpr.varKinds, varKinds_idPorts, List.nil_append, List.append_nil, List.length_append,
    varKinds_length_sideEO Cat ws i false D sL, varKinds_length_sideEO Cat ws i true D sR, layerKeys]

section TextKeys

variable {Cat ws} {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature}

/-- **The keys of a side of the expansion are those of the side given by its currents.** -/
theorem sideKeys_eq_sideKeysO (htr : ∀ (L : List (ℕ × Bool)) (M : ℕ), Cat.trF ws L M = Cat.trW (Cat.pws ws L) M)
    {K : RecordKit} {i ji ja : ℕ} {c₁ cS cT : List Item} {o : Option (RotSide P)} (i' : ℕ) (s : Bool)
    (xk : List PlusVarKey)
    (hspec : SideSpec Cat ws leg K i ji ja (WordNode.dualWord (Cat.pws ws (Cat.ports ws c₁))) (itemsWord ws cS)
      (itemsWord ws cT) o)
    (hw : RotSideWires o cS cT) :
    sideKeys Cat ws i' s (dualPorts (Cat.ports ws c₁)) true cS cT xk =
      sideKeysO i' s (dualPorts (Cat.ports ws c₁)) (sideCurs o) := by
  cases o with
  | none =>
      obtain ⟨rfl, rfl⟩ := hw.1 rfl
      rfl
  | some sp =>
      obtain ⟨a, b, N, rfl, rfl, hwa, hbk, hrt, hwb, hinc, hc⟩ := sideSpec_some_wires Cat hspec (hw.2 sp rfl)
      set D := dualPorts (Cat.ports ws c₁) with hD
      have hpw : Cat.portsWord ws D = WordNode.dualWord (Cat.pws ws (Cat.ports ws c₁)) := by
        rw [show Cat.portsWord ws D = Cat.pws ws D from rfl, hD, pws_dualPorts]
      have hcond : (Cat.inclusion (Cat.side a) a).isSome ∧
          Cat.bank (Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N) ∧
          Cat.trF ws D (Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N) = N ∧
          Cat.wl b = [(Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N, true)] := by
        rw [hpw]
        refine ⟨hinc, hbk, ?_, hwb⟩
        rw [htr, hD, pws_dualPorts]
        exact hrt
      rw [hc]
      simp only [sideKeys, if_true, hwa, if_pos hcond, sideKeysO]

/-- **The keys of the map of a rotated form in the expansion**, where its sides are given by their currents: the keys
of the layer of the sides, then those of the map. -/
theorem rotTextKeys_eq_layer (htr : ∀ (L : List (ℕ × Bool)) (M : ℕ), Cat.trF ws L M = Cat.trW (Cat.pws ws L) M)
    {K : RecordKit} {legs : ℕ → Option (List Item × List Item)} {i tR tL j k : ℕ} {env : ℕ → List PlusVarKey}
    {lR lL lJ cJ cR cL cLt cRt : List Item × List Item} {oR oL : Option (RotSide P)}
    (hlR : legs tR = some lR) (hlL : legs tL = some lL) (hlJ : legs j = some lJ)
    (hcJ : splitItems ws k lJ.2 = some cJ) (hcR : splitItems ws ((itemsWord ws lR.1).length - k) lR.1 = some cR)
    (hcL : splitItems ws ((itemsWord ws lL.1).length - k) lL.1 = some cL) (hcLt : splitItems ws k lL.2 = some cLt)
    (hcRt : splitItems ws k lR.2 = some cRt) (hok : cJ.1.all (itemIsNode ws) = true)
    (hR : SideSpec Cat ws leg K i 0 3 (WordNode.dualWord (Cat.pws ws (Cat.ports ws cJ.1))) (itemsWord ws cR.1)
      (itemsWord ws cRt.2) oR)
    (hL : SideSpec Cat ws leg K i 1 2 (WordNode.dualWord (Cat.pws ws (Cat.ports ws cJ.1))) (itemsWord ws cL.1)
      (itemsWord ws cLt.2) oL)
    (hwR : RotSideWires oR cR.1 cRt.2) (hwL : RotSideWires oL cL.1 cLt.2) :
    rotTextKeys Cat ws legs i tR tL j k env =
      layerKeys i (dualPorts (Cat.ports ws cJ.1)) (sideCurs oR) (sideCurs oL) ++ env j := by
  simp only [rotTextKeys, hlR, hlL, hlJ, hcJ, hcR, hcL, hcLt, hcRt, hok, layerKeys,
    sideKeys_eq_sideKeysO htr i false (env tL) hL hwL, sideKeys_eq_sideKeysO htr i true (env tR) hR hwR]

end TextKeys

end SymPlGH.Paper.Section14Record
