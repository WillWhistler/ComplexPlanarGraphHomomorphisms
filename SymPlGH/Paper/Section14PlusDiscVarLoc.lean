module

public import SymPlGH.Paper.Section14PlusDiscLetterMapLeafSim
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPaintGoodCross
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPos
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveSplice
public import SymPlGH.Paper.Section14PlusDiscNamesCorr
public import SymPlGH.Paper.Section14PlusTextDiscKeys

/-!
# The readers of the variables at the local tensors of `D⁺` under the letter map (Section 14.10, Lemma 14.47)

A compressed expression `e` standing in two texts `cT` and `cD` (at the leaves `oT`, `oD`, from the variables `vbT`,
`vbD`) has its readers at the same places in both: the reader of a variable `v` of `cT` inside `e` is carried by the
shift of the leaves to the reader of the variable `v - vbT + vbD` of `cD` (`varLetters_transfer`). So where a root
entry of the letter map of `D⁺` is a local tensor standing at the leaf of the entry in the disc, the letter map takes the
readers of `e` in `cT` to the readers of `e` in `cD`, and with the keys of the variables of `e` in the two texts agreeing
position by position, to readers of variables with the same key (`readerKeys_loc`).

The property of a letter map of carrying the readers of a set of letters to readers with the same keys is
`ReaderKeys`; it is local (`ReaderKeys.mono`, `ReaderKeys.union`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

section Transfer

variable {n : ℕ} {S : CouponSignature n}

/-- **The readers of an expression standing in two texts**: the reader of a variable of `cT` inside `e` is carried by
the shift of the leaves of `e` to the reader of the shifted variable of `cD`. -/
theorem varLetters_transfer {cT cD e : CExpr S} {oT iT vbT oD iD vbD : ℕ} (ht : PosAt cT e oT iT vbT)
    (hd : PosAt cD e oD iD vbD) {x : ℕ × ℕ} {v : ℕ} (hv : (x, v) ∈ varLetters cT 0 0) (hlo : oT ≤ x.1)
    (hhi : x.1 < oT + leafCount e) :
    ((oD + (x.1 - oT), x.2), v - vbT + vbD) ∈ varLetters cD 0 0 ∧ vbT ≤ v ∧ v < vbT + nVars e := by
  have he := varLetters_local ht x v hv hlo hhi
  have hb := varLetters_bounds_gen e vbT oT x v he
  have hr := varLetters_snd_range e vbT oT x v he
  refine ⟨varLetters_posAt hd _ ?_, hb.2.2, hr.2⟩
  rw [varLetters_shift e vbT vbD oT oD]
  refine List.mem_map.mpr ⟨(x, v), he, ?_⟩
  show ((x.1 - oT + oD, x.2), v - vbT + vbD) = ((oD + (x.1 - oT), x.2), v - vbT + vbD)
  rw [Nat.add_comm (x.1 - oT) oD]

end Transfer

section ReaderKeys

variable {n : ℕ} {S : CouponSignature n}

/-- **A letter map carrying the readers of the variables of `cT` at the letters of `U` to readers of variables of `cD`
with the same keys** (keys `kT` of `cT`, `kD` of `cD`). -/
def ReaderKeys (kT kD : List PlusVarKey) (cT cD : CExpr S) (lm : ℕ × ℕ → ℕ × ℕ) (U : ℕ × ℕ → Prop) : Prop :=
  ∀ x v, U x → (x, v) ∈ varLetters cT 0 0 → ∃ vD, (lm x, vD) ∈ varLetters cD 0 0 ∧ kD[vD]? = kT[v]?

theorem ReaderKeys.mono {kT kD : List PlusVarKey} {cT cD : CExpr S} {lm : ℕ × ℕ → ℕ × ℕ} {U U' : ℕ × ℕ → Prop}
    (h : ReaderKeys kT kD cT cD lm U) (hU : ∀ x, U' x → U x) : ReaderKeys kT kD cT cD lm U' :=
  fun x v hx hv => h x v (hU x hx) hv

theorem ReaderKeys.union {kT kD : List PlusVarKey} {cT cD : CExpr S} {lm : ℕ × ℕ → ℕ × ℕ} {U U' : ℕ × ℕ → Prop}
    (h : ReaderKeys kT kD cT cD lm U) (h' : ReaderKeys kT kD cT cD lm U') :
    ReaderKeys kT kD cT cD lm fun x => U x ∨ U' x :=
  fun x v hx hv => hx.elim (fun hx => h x v hx hv) (fun hx => h' x v hx hv)

/-- **Readers with the same place**: a letter map that is the shift of the leaves of an expression standing in both
texts, with the keys of its variables agreeing position by position, carries its readers to readers with the same
keys. -/
theorem readerKeys_shift {kT kD : List PlusVarKey} {cT cD e : CExpr S} {oT iT vbT oD iD vbD : ℕ}
    (ht : PosAt cT e oT iT vbT) (hd : PosAt cD e oD iD vbD) {lm : ℕ × ℕ → ℕ × ℕ}
    (hlm : ∀ x, oT ≤ x.1 → x.1 < oT + leafCount e → lm x = (oD + (x.1 - oT), x.2))
    (hkey : ∀ m < nVars e, kD[vbD + m]? = kT[vbT + m]?) :
    ReaderKeys kT kD cT cD lm fun x => oT ≤ x.1 ∧ x.1 < oT + leafCount e := by
  intro x v ⟨hlo, hhi⟩ hv
  obtain ⟨h1, h2, h3⟩ := varLetters_transfer ht hd hv hlo hhi
  refine ⟨v - vbT + vbD, by rw [hlm x hlo hhi]; exact h1, ?_⟩
  have := hkey (v - vbT) (by omega)
  rwa [show vbD + (v - vbT) = v - vbT + vbD by omega, show vbT + (v - vbT) = v by omega] at this

end ReaderKeys

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}
  {pos q : List Step} {w : Word} {oT oD : ℕ} {cD : CExpr P.R.signature}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap cD

/-- **The readers of a local tensor under the letter map of `D⁺`**: a local tensor `e` at the leaf `oT` of `cT` from
the variable `vbT`, whose root entry lies at the leaf `oD` of `cD` where `e` stands too from the variable `vbD`, with the
keys of its variables agreeing position by position: the letter map takes the readers of `e` in `cT` to readers of
variables of `cD` with the same keys. -/
theorem readerKeys_loc {kT kD : List PlusVarKey} {cT e : CExpr P.R.signature} {iT vbT iD vbD : ℕ}
    (hext : ∀ base o tag args x y, extMap base o tag args x = some y → extCov o tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (he : (pos, w, (q, oT, LetterPart.loc (leafCount e))) ∈ 𝐄) (hbase : compressedBase cD (pos ++ q) 0 = oD)
    (ht : PosAt cT e oT iT vbT) (hd : PosAt cD e oD iD vbD)
    (hkey : ∀ m < nVars e, kD[vbD + m]? = kT[vbT + m]?) :
    ReaderKeys kT kD cT cD 𝐌 fun x => oT ≤ x.1 ∧ x.1 < oT + leafCount e :=
  readerKeys_shift ht hd (fun _ hlo hhi => letterMapD'_loc_apart hext hap he hbase hlo hhi) hkey

end SymPlGH.Paper.Section14Record
