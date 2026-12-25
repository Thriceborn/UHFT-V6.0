/-
  UHFT/CoreAuditNext10/C26OllivierRicciL5CTQWAndBatemanRanadaHopfion20.lean
  Author: Golden Shadow (Hallelujah Protocol v2.0 — 0 PII)
  License: MIT / CC0-1.0
  Baseline: UHFT v5.6.1 CoreAuditNext10 (Wave 10 Module #2 — 20 Theorems, Branches 1 & 5)
  Status: UNVERIFIED CANDIDATE (v2) — PENDING LOCAL `lake env lean` & `#print axioms`
  Compliance (lean_rules.txt):
    - Rule 1: Zero mock verification; requires local exit 0 + `#print axioms` audit.
    - Rule 2: Formalizes the pushed-open boundaries of Branches 1 & 5:
              (1) Exact 26x26 graph metric `dist26` of `C_26(D_3h)`, girth >= 5 (zero triangles / 4-cycles),
                  universal 1-Lipschitz Kantorovich dual witness `phiEdge e w = min(d(w,b1), d(w,b2), d(w,v)+1)`
                  matching primal transport cost on ALL 39/39 edges, exact **Lin-Lu-Yau Ollivier-Ricci
                  Classification** (`k_LLY = -1/3` on all 18 `(5,6)` hexagon edges, `k_LLY = 0` on all 21
                  `(5,5)` pentagon-pentagon edges, total curvature `-6` vs `0` on `C_20`), and exact Wiener
                  index `W(C_26) = 987` & diameter `6`;
              (2) Exact `L_5` bipyramid CTQW pole-to-pole transfer amplitude `U(t)_(1,0) = 1/5 - (1/2)e^(-3it)
                  + (3/10)e^(-5it)`, pure trigonometric **Algebraic PST Obstruction** (`cos 3t = -1` and
                  `cos 5t = 1` impossible for all `t : R`), and exact peak fidelity `|U(2pi/5)|^2 = (5+sqrt(5))/8`;
              (3) Complete 3D **Bateman-Ranada `(p,q)` Torus-Knot Hopfion** vector calculus: exact `S^3` Hopf map
                  `|alpha|^2 + |beta|^2 = 1`, exact cross-product derivation of `F_11 = E_11 + i B_11`, exact
                  nullity (`E.B = 0`, `|E|^2 = |B|^2`) & spherical energy density `32/(r^2+1)^4`, exact Gauss
                  laws (`div E = 0`, `div B = 0` via `HasDerivAt`), general `(p,q)` & `U(1)` duality preservation,
                  and exact luminal Poynting flow `|E x B|^2 = u^2`;
              (4) Exact 3D **Crystallographic Restriction Theorem** (`1 + 2 cos theta in Z -> 2 cos theta in {-2,-1,0,1,2}`)
                  and 5-fold `I_h / W(H_4)` non-crystallographic obstruction (`(sqrt(5)-1)/2 not in Z`).
    - Rule 3: Strictly standard axioms only (zero escape hatches or custom declarations).
-/

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace UHFT.CoreAuditNext10.C26OllivierRicciL5CTQWAndBatemanRanadaHopfion

/-! ### 0. Sparse `C_26(D_3h)` Graph, Exact BFS Metric `dist26` & Kantorovich Witness -/

def nbr0 (i : Fin 26) : Fin 26 :=
  match i.val with
  | 0 => ⟨2, by decide⟩
  | 1 => ⟨5, by decide⟩
  | 2 => ⟨0, by decide⟩
  | 3 => ⟨0, by decide⟩
  | 4 => ⟨0, by decide⟩
  | 5 => ⟨1, by decide⟩
  | 6 => ⟨1, by decide⟩
  | 7 => ⟨1, by decide⟩
  | 8 => ⟨2, by decide⟩
  | 9 => ⟨2, by decide⟩
  | 10 => ⟨3, by decide⟩
  | 11 => ⟨3, by decide⟩
  | 12 => ⟨4, by decide⟩
  | 13 => ⟨4, by decide⟩
  | 14 => ⟨5, by decide⟩
  | 15 => ⟨5, by decide⟩
  | 16 => ⟨6, by decide⟩
  | 17 => ⟨6, by decide⟩
  | 18 => ⟨7, by decide⟩
  | 19 => ⟨7, by decide⟩
  | 20 => ⟨8, by decide⟩
  | 21 => ⟨9, by decide⟩
  | 22 => ⟨10, by decide⟩
  | 23 => ⟨11, by decide⟩
  | 24 => ⟨12, by decide⟩
  | _ => ⟨13, by decide⟩

def nbr1 (i : Fin 26) : Fin 26 :=
  match i.val with
  | 0 => ⟨3, by decide⟩
  | 1 => ⟨6, by decide⟩
  | 2 => ⟨8, by decide⟩
  | 3 => ⟨10, by decide⟩
  | 4 => ⟨12, by decide⟩
  | 5 => ⟨14, by decide⟩
  | 6 => ⟨16, by decide⟩
  | 7 => ⟨18, by decide⟩
  | 8 => ⟨13, by decide⟩
  | 9 => ⟨10, by decide⟩
  | 10 => ⟨9, by decide⟩
  | 11 => ⟨12, by decide⟩
  | 12 => ⟨11, by decide⟩
  | 13 => ⟨8, by decide⟩
  | 14 => ⟨19, by decide⟩
  | 15 => ⟨16, by decide⟩
  | 16 => ⟨15, by decide⟩
  | 17 => ⟨18, by decide⟩
  | 18 => ⟨17, by decide⟩
  | 19 => ⟨14, by decide⟩
  | 20 => ⟨14, by decide⟩
  | 21 => ⟨15, by decide⟩
  | 22 => ⟨16, by decide⟩
  | 23 => ⟨17, by decide⟩
  | 24 => ⟨18, by decide⟩
  | _ => ⟨19, by decide⟩

def nbr2 (i : Fin 26) : Fin 26 :=
  match i.val with
  | 0 => ⟨4, by decide⟩
  | 1 => ⟨7, by decide⟩
  | 2 => ⟨9, by decide⟩
  | 3 => ⟨11, by decide⟩
  | 4 => ⟨13, by decide⟩
  | 5 => ⟨15, by decide⟩
  | 6 => ⟨17, by decide⟩
  | 7 => ⟨19, by decide⟩
  | 8 => ⟨20, by decide⟩
  | 9 => ⟨21, by decide⟩
  | 10 => ⟨22, by decide⟩
  | 11 => ⟨23, by decide⟩
  | 12 => ⟨24, by decide⟩
  | 13 => ⟨25, by decide⟩
  | 14 => ⟨20, by decide⟩
  | 15 => ⟨21, by decide⟩
  | 16 => ⟨22, by decide⟩
  | 17 => ⟨23, by decide⟩
  | 18 => ⟨24, by decide⟩
  | 19 => ⟨25, by decide⟩
  | 20 => ⟨21, by decide⟩
  | 21 => ⟨20, by decide⟩
  | 22 => ⟨23, by decide⟩
  | 23 => ⟨22, by decide⟩
  | 24 => ⟨25, by decide⟩
  | _ => ⟨24, by decide⟩

def adj26 (u v : Fin 26) : Bool :=
  v == nbr0 u || v == nbr1 u || v == nbr2 u

def edgeU (i : Fin 39) : Fin 26 :=
  match i.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨0, by decide⟩
  | 3 => ⟨1, by decide⟩
  | 4 => ⟨0, by decide⟩
  | 5 => ⟨1, by decide⟩
  | 6 => ⟨2, by decide⟩
  | 7 => ⟨2, by decide⟩
  | 8 => ⟨5, by decide⟩
  | 9 => ⟨5, by decide⟩
  | 10 => ⟨3, by decide⟩
  | 11 => ⟨3, by decide⟩
  | 12 => ⟨6, by decide⟩
  | 13 => ⟨6, by decide⟩
  | 14 => ⟨4, by decide⟩
  | 15 => ⟨4, by decide⟩
  | 16 => ⟨7, by decide⟩
  | 17 => ⟨7, by decide⟩
  | 18 => ⟨9, by decide⟩
  | 19 => ⟨15, by decide⟩
  | 20 => ⟨11, by decide⟩
  | 21 => ⟨17, by decide⟩
  | 22 => ⟨13, by decide⟩
  | 23 => ⟨19, by decide⟩
  | 24 => ⟨8, by decide⟩
  | 25 => ⟨14, by decide⟩
  | 26 => ⟨9, by decide⟩
  | 27 => ⟨15, by decide⟩
  | 28 => ⟨10, by decide⟩
  | 29 => ⟨16, by decide⟩
  | 30 => ⟨11, by decide⟩
  | 31 => ⟨17, by decide⟩
  | 32 => ⟨12, by decide⟩
  | 33 => ⟨18, by decide⟩
  | 34 => ⟨13, by decide⟩
  | 35 => ⟨19, by decide⟩
  | 36 => ⟨20, by decide⟩
  | 37 => ⟨22, by decide⟩
  | _ => ⟨24, by decide⟩

def edgeV (i : Fin 39) : Fin 26 :=
  match i.val with
  | 0 => ⟨2, by decide⟩
  | 1 => ⟨5, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨6, by decide⟩
  | 4 => ⟨4, by decide⟩
  | 5 => ⟨7, by decide⟩
  | 6 => ⟨8, by decide⟩
  | 7 => ⟨9, by decide⟩
  | 8 => ⟨14, by decide⟩
  | 9 => ⟨15, by decide⟩
  | 10 => ⟨10, by decide⟩
  | 11 => ⟨11, by decide⟩
  | 12 => ⟨16, by decide⟩
  | 13 => ⟨17, by decide⟩
  | 14 => ⟨12, by decide⟩
  | 15 => ⟨13, by decide⟩
  | 16 => ⟨18, by decide⟩
  | 17 => ⟨19, by decide⟩
  | 18 => ⟨10, by decide⟩
  | 19 => ⟨16, by decide⟩
  | 20 => ⟨12, by decide⟩
  | 21 => ⟨18, by decide⟩
  | 22 => ⟨8, by decide⟩
  | 23 => ⟨14, by decide⟩
  | 24 => ⟨20, by decide⟩
  | 25 => ⟨20, by decide⟩
  | 26 => ⟨21, by decide⟩
  | 27 => ⟨21, by decide⟩
  | 28 => ⟨22, by decide⟩
  | 29 => ⟨22, by decide⟩
  | 30 => ⟨23, by decide⟩
  | 31 => ⟨23, by decide⟩
  | 32 => ⟨24, by decide⟩
  | 33 => ⟨24, by decide⟩
  | 34 => ⟨25, by decide⟩
  | 35 => ⟨25, by decide⟩
  | 36 => ⟨21, by decide⟩
  | 37 => ⟨23, by decide⟩
  | _ => ⟨25, by decide⟩

def edgeA0 (i : Fin 39) : Fin 26 :=
  match i.val with
  | 0 => ⟨3, by decide⟩
  | 1 => ⟨6, by decide⟩
  | 2 => ⟨2, by decide⟩
  | 3 => ⟨5, by decide⟩
  | 4 => ⟨2, by decide⟩
  | 5 => ⟨5, by decide⟩
  | 6 => ⟨0, by decide⟩
  | 7 => ⟨0, by decide⟩
  | 8 => ⟨1, by decide⟩
  | 9 => ⟨1, by decide⟩
  | 10 => ⟨0, by decide⟩
  | 11 => ⟨0, by decide⟩
  | 12 => ⟨1, by decide⟩
  | 13 => ⟨1, by decide⟩
  | 14 => ⟨0, by decide⟩
  | 15 => ⟨0, by decide⟩
  | 16 => ⟨1, by decide⟩
  | 17 => ⟨1, by decide⟩
  | 18 => ⟨2, by decide⟩
  | 19 => ⟨5, by decide⟩
  | 20 => ⟨3, by decide⟩
  | 21 => ⟨6, by decide⟩
  | 22 => ⟨4, by decide⟩
  | 23 => ⟨7, by decide⟩
  | 24 => ⟨2, by decide⟩
  | 25 => ⟨5, by decide⟩
  | 26 => ⟨2, by decide⟩
  | 27 => ⟨5, by decide⟩
  | 28 => ⟨3, by decide⟩
  | 29 => ⟨6, by decide⟩
  | 30 => ⟨3, by decide⟩
  | 31 => ⟨6, by decide⟩
  | 32 => ⟨4, by decide⟩
  | 33 => ⟨7, by decide⟩
  | 34 => ⟨4, by decide⟩
  | 35 => ⟨7, by decide⟩
  | 36 => ⟨8, by decide⟩
  | 37 => ⟨10, by decide⟩
  | _ => ⟨12, by decide⟩

def edgeA1 (i : Fin 39) : Fin 26 :=
  match i.val with
  | 0 => ⟨4, by decide⟩
  | 1 => ⟨7, by decide⟩
  | 2 => ⟨4, by decide⟩
  | 3 => ⟨7, by decide⟩
  | 4 => ⟨3, by decide⟩
  | 5 => ⟨6, by decide⟩
  | 6 => ⟨9, by decide⟩
  | 7 => ⟨8, by decide⟩
  | 8 => ⟨15, by decide⟩
  | 9 => ⟨14, by decide⟩
  | 10 => ⟨11, by decide⟩
  | 11 => ⟨10, by decide⟩
  | 12 => ⟨17, by decide⟩
  | 13 => ⟨16, by decide⟩
  | 14 => ⟨13, by decide⟩
  | 15 => ⟨12, by decide⟩
  | 16 => ⟨19, by decide⟩
  | 17 => ⟨18, by decide⟩
  | 18 => ⟨21, by decide⟩
  | 19 => ⟨21, by decide⟩
  | 20 => ⟨23, by decide⟩
  | 21 => ⟨23, by decide⟩
  | 22 => ⟨25, by decide⟩
  | 23 => ⟨25, by decide⟩
  | 24 => ⟨13, by decide⟩
  | 25 => ⟨19, by decide⟩
  | 26 => ⟨10, by decide⟩
  | 27 => ⟨16, by decide⟩
  | 28 => ⟨9, by decide⟩
  | 29 => ⟨15, by decide⟩
  | 30 => ⟨12, by decide⟩
  | 31 => ⟨18, by decide⟩
  | 32 => ⟨11, by decide⟩
  | 33 => ⟨17, by decide⟩
  | 34 => ⟨8, by decide⟩
  | 35 => ⟨14, by decide⟩
  | 36 => ⟨14, by decide⟩
  | 37 => ⟨16, by decide⟩
  | _ => ⟨18, by decide⟩

def edgeB0 (i : Fin 39) : Fin 26 :=
  match i.val with
  | 0 => ⟨8, by decide⟩
  | 1 => ⟨14, by decide⟩
  | 2 => ⟨10, by decide⟩
  | 3 => ⟨16, by decide⟩
  | 4 => ⟨12, by decide⟩
  | 5 => ⟨18, by decide⟩
  | 6 => ⟨13, by decide⟩
  | 7 => ⟨10, by decide⟩
  | 8 => ⟨19, by decide⟩
  | 9 => ⟨16, by decide⟩
  | 10 => ⟨9, by decide⟩
  | 11 => ⟨12, by decide⟩
  | 12 => ⟨15, by decide⟩
  | 13 => ⟨18, by decide⟩
  | 14 => ⟨11, by decide⟩
  | 15 => ⟨8, by decide⟩
  | 16 => ⟨17, by decide⟩
  | 17 => ⟨14, by decide⟩
  | 18 => ⟨3, by decide⟩
  | 19 => ⟨6, by decide⟩
  | 20 => ⟨4, by decide⟩
  | 21 => ⟨7, by decide⟩
  | 22 => ⟨2, by decide⟩
  | 23 => ⟨5, by decide⟩
  | 24 => ⟨14, by decide⟩
  | 25 => ⟨8, by decide⟩
  | 26 => ⟨15, by decide⟩
  | 27 => ⟨9, by decide⟩
  | 28 => ⟨16, by decide⟩
  | 29 => ⟨10, by decide⟩
  | 30 => ⟨17, by decide⟩
  | 31 => ⟨11, by decide⟩
  | 32 => ⟨18, by decide⟩
  | 33 => ⟨12, by decide⟩
  | 34 => ⟨19, by decide⟩
  | 35 => ⟨13, by decide⟩
  | 36 => ⟨9, by decide⟩
  | 37 => ⟨11, by decide⟩
  | _ => ⟨13, by decide⟩

def edgeB1 (i : Fin 39) : Fin 26 :=
  match i.val with
  | 0 => ⟨9, by decide⟩
  | 1 => ⟨15, by decide⟩
  | 2 => ⟨11, by decide⟩
  | 3 => ⟨17, by decide⟩
  | 4 => ⟨13, by decide⟩
  | 5 => ⟨19, by decide⟩
  | 6 => ⟨20, by decide⟩
  | 7 => ⟨21, by decide⟩
  | 8 => ⟨20, by decide⟩
  | 9 => ⟨21, by decide⟩
  | 10 => ⟨22, by decide⟩
  | 11 => ⟨23, by decide⟩
  | 12 => ⟨22, by decide⟩
  | 13 => ⟨23, by decide⟩
  | 14 => ⟨24, by decide⟩
  | 15 => ⟨25, by decide⟩
  | 16 => ⟨24, by decide⟩
  | 17 => ⟨25, by decide⟩
  | 18 => ⟨22, by decide⟩
  | 19 => ⟨22, by decide⟩
  | 20 => ⟨24, by decide⟩
  | 21 => ⟨24, by decide⟩
  | 22 => ⟨20, by decide⟩
  | 23 => ⟨20, by decide⟩
  | 24 => ⟨21, by decide⟩
  | 25 => ⟨21, by decide⟩
  | 26 => ⟨20, by decide⟩
  | 27 => ⟨20, by decide⟩
  | 28 => ⟨23, by decide⟩
  | 29 => ⟨23, by decide⟩
  | 30 => ⟨22, by decide⟩
  | 31 => ⟨22, by decide⟩
  | 32 => ⟨25, by decide⟩
  | 33 => ⟨25, by decide⟩
  | 34 => ⟨24, by decide⟩
  | 35 => ⟨24, by decide⟩
  | 36 => ⟨15, by decide⟩
  | 37 => ⟨17, by decide⟩
  | _ => ⟨19, by decide⟩

def isHexEdge (i : Fin 39) : Bool :=
  match i.val with
  | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 => true
  | _ => false

def dist26 (u v : Fin 26) : ℕ :=
  match u.val with
  | 0 => match v.val with | 0 => 0 | 1 => 6 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 5 | 6 => 5 | 7 => 5 | 8 => 2 | 9 => 2 | 10 => 2 | 11 => 2 | 12 => 2 | 13 => 2 | 14 => 4 | 15 => 4 | 16 => 4 | 17 => 4 | 18 => 4 | 19 => 4 | 20 => 3 | 21 => 3 | 22 => 3 | 23 => 3 | 24 => 3 | _ => 3
  | 1 => match v.val with | 0 => 6 | 1 => 0 | 2 => 5 | 3 => 5 | 4 => 5 | 5 => 1 | 6 => 1 | 7 => 1 | 8 => 4 | 9 => 4 | 10 => 4 | 11 => 4 | 12 => 4 | 13 => 4 | 14 => 2 | 15 => 2 | 16 => 2 | 17 => 2 | 18 => 2 | 19 => 2 | 20 => 3 | 21 => 3 | 22 => 3 | 23 => 3 | 24 => 3 | _ => 3
  | 2 => match v.val with | 0 => 1 | 1 => 5 | 2 => 0 | 3 => 2 | 4 => 2 | 5 => 4 | 6 => 5 | 7 => 5 | 8 => 1 | 9 => 1 | 10 => 2 | 11 => 3 | 12 => 3 | 13 => 2 | 14 => 3 | 15 => 3 | 16 => 4 | 17 => 5 | 18 => 5 | 19 => 4 | 20 => 2 | 21 => 2 | 22 => 3 | 23 => 4 | 24 => 4 | _ => 3
  | 3 => match v.val with | 0 => 1 | 1 => 5 | 2 => 2 | 3 => 0 | 4 => 2 | 5 => 5 | 6 => 4 | 7 => 5 | 8 => 3 | 9 => 2 | 10 => 1 | 11 => 1 | 12 => 2 | 13 => 3 | 14 => 5 | 15 => 4 | 16 => 3 | 17 => 3 | 18 => 4 | 19 => 5 | 20 => 4 | 21 => 3 | 22 => 2 | 23 => 2 | 24 => 3 | _ => 4
  | 4 => match v.val with | 0 => 1 | 1 => 5 | 2 => 2 | 3 => 2 | 4 => 0 | 5 => 5 | 6 => 5 | 7 => 4 | 8 => 2 | 9 => 3 | 10 => 3 | 11 => 2 | 12 => 1 | 13 => 1 | 14 => 4 | 15 => 5 | 16 => 5 | 17 => 4 | 18 => 3 | 19 => 3 | 20 => 3 | 21 => 4 | 22 => 4 | 23 => 3 | 24 => 2 | _ => 2
  | 5 => match v.val with | 0 => 5 | 1 => 1 | 2 => 4 | 3 => 5 | 4 => 5 | 5 => 0 | 6 => 2 | 7 => 2 | 8 => 3 | 9 => 3 | 10 => 4 | 11 => 5 | 12 => 5 | 13 => 4 | 14 => 1 | 15 => 1 | 16 => 2 | 17 => 3 | 18 => 3 | 19 => 2 | 20 => 2 | 21 => 2 | 22 => 3 | 23 => 4 | 24 => 4 | _ => 3
  | 6 => match v.val with | 0 => 5 | 1 => 1 | 2 => 5 | 3 => 4 | 4 => 5 | 5 => 2 | 6 => 0 | 7 => 2 | 8 => 5 | 9 => 4 | 10 => 3 | 11 => 3 | 12 => 4 | 13 => 5 | 14 => 3 | 15 => 2 | 16 => 1 | 17 => 1 | 18 => 2 | 19 => 3 | 20 => 4 | 21 => 3 | 22 => 2 | 23 => 2 | 24 => 3 | _ => 4
  | 7 => match v.val with | 0 => 5 | 1 => 1 | 2 => 5 | 3 => 5 | 4 => 4 | 5 => 2 | 6 => 2 | 7 => 0 | 8 => 4 | 9 => 5 | 10 => 5 | 11 => 4 | 12 => 3 | 13 => 3 | 14 => 2 | 15 => 3 | 16 => 3 | 17 => 2 | 18 => 1 | 19 => 1 | 20 => 3 | 21 => 4 | 22 => 4 | 23 => 3 | 24 => 2 | _ => 2
  | 8 => match v.val with | 0 => 2 | 1 => 4 | 2 => 1 | 3 => 3 | 4 => 2 | 5 => 3 | 6 => 5 | 7 => 4 | 8 => 0 | 9 => 2 | 10 => 3 | 11 => 4 | 12 => 3 | 13 => 1 | 14 => 2 | 15 => 3 | 16 => 4 | 17 => 5 | 18 => 4 | 19 => 3 | 20 => 1 | 21 => 2 | 22 => 4 | 23 => 5 | 24 => 3 | _ => 2
  | 9 => match v.val with | 0 => 2 | 1 => 4 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 3 | 6 => 4 | 7 => 5 | 8 => 2 | 9 => 0 | 10 => 1 | 11 => 3 | 12 => 4 | 13 => 3 | 14 => 3 | 15 => 2 | 16 => 3 | 17 => 4 | 18 => 5 | 19 => 4 | 20 => 2 | 21 => 1 | 22 => 2 | 23 => 3 | 24 => 5 | _ => 4
  | 10 => match v.val with | 0 => 2 | 1 => 4 | 2 => 2 | 3 => 1 | 4 => 3 | 5 => 4 | 6 => 3 | 7 => 5 | 8 => 3 | 9 => 1 | 10 => 0 | 11 => 2 | 12 => 3 | 13 => 4 | 14 => 4 | 15 => 3 | 16 => 2 | 17 => 3 | 18 => 4 | 19 => 5 | 20 => 3 | 21 => 2 | 22 => 1 | 23 => 2 | 24 => 4 | _ => 5
  | 11 => match v.val with | 0 => 2 | 1 => 4 | 2 => 3 | 3 => 1 | 4 => 2 | 5 => 5 | 6 => 3 | 7 => 4 | 8 => 4 | 9 => 3 | 10 => 2 | 11 => 0 | 12 => 1 | 13 => 3 | 14 => 5 | 15 => 4 | 16 => 3 | 17 => 2 | 18 => 3 | 19 => 4 | 20 => 5 | 21 => 4 | 22 => 2 | 23 => 1 | 24 => 2 | _ => 3
  | 12 => match v.val with | 0 => 2 | 1 => 4 | 2 => 3 | 3 => 2 | 4 => 1 | 5 => 5 | 6 => 4 | 7 => 3 | 8 => 3 | 9 => 4 | 10 => 3 | 11 => 1 | 12 => 0 | 13 => 2 | 14 => 4 | 15 => 5 | 16 => 4 | 17 => 3 | 18 => 2 | 19 => 3 | 20 => 4 | 21 => 5 | 22 => 3 | 23 => 2 | 24 => 1 | _ => 2
  | 13 => match v.val with | 0 => 2 | 1 => 4 | 2 => 2 | 3 => 3 | 4 => 1 | 5 => 4 | 6 => 5 | 7 => 3 | 8 => 1 | 9 => 3 | 10 => 4 | 11 => 3 | 12 => 2 | 13 => 0 | 14 => 3 | 15 => 4 | 16 => 5 | 17 => 4 | 18 => 3 | 19 => 2 | 20 => 2 | 21 => 3 | 22 => 5 | 23 => 4 | 24 => 2 | _ => 1
  | 14 => match v.val with | 0 => 4 | 1 => 2 | 2 => 3 | 3 => 5 | 4 => 4 | 5 => 1 | 6 => 3 | 7 => 2 | 8 => 2 | 9 => 3 | 10 => 4 | 11 => 5 | 12 => 4 | 13 => 3 | 14 => 0 | 15 => 2 | 16 => 3 | 17 => 4 | 18 => 3 | 19 => 1 | 20 => 1 | 21 => 2 | 22 => 4 | 23 => 5 | 24 => 3 | _ => 2
  | 15 => match v.val with | 0 => 4 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 1 | 6 => 2 | 7 => 3 | 8 => 3 | 9 => 2 | 10 => 3 | 11 => 4 | 12 => 5 | 13 => 4 | 14 => 2 | 15 => 0 | 16 => 1 | 17 => 3 | 18 => 4 | 19 => 3 | 20 => 2 | 21 => 1 | 22 => 2 | 23 => 3 | 24 => 5 | _ => 4
  | 16 => match v.val with | 0 => 4 | 1 => 2 | 2 => 4 | 3 => 3 | 4 => 5 | 5 => 2 | 6 => 1 | 7 => 3 | 8 => 4 | 9 => 3 | 10 => 2 | 11 => 3 | 12 => 4 | 13 => 5 | 14 => 3 | 15 => 1 | 16 => 0 | 17 => 2 | 18 => 3 | 19 => 4 | 20 => 3 | 21 => 2 | 22 => 1 | 23 => 2 | 24 => 4 | _ => 5
  | 17 => match v.val with | 0 => 4 | 1 => 2 | 2 => 5 | 3 => 3 | 4 => 4 | 5 => 3 | 6 => 1 | 7 => 2 | 8 => 5 | 9 => 4 | 10 => 3 | 11 => 2 | 12 => 3 | 13 => 4 | 14 => 4 | 15 => 3 | 16 => 2 | 17 => 0 | 18 => 1 | 19 => 3 | 20 => 5 | 21 => 4 | 22 => 2 | 23 => 1 | 24 => 2 | _ => 3
  | 18 => match v.val with | 0 => 4 | 1 => 2 | 2 => 5 | 3 => 4 | 4 => 3 | 5 => 3 | 6 => 2 | 7 => 1 | 8 => 4 | 9 => 5 | 10 => 4 | 11 => 3 | 12 => 2 | 13 => 3 | 14 => 3 | 15 => 4 | 16 => 3 | 17 => 1 | 18 => 0 | 19 => 2 | 20 => 4 | 21 => 5 | 22 => 3 | 23 => 2 | 24 => 1 | _ => 2
  | 19 => match v.val with | 0 => 4 | 1 => 2 | 2 => 4 | 3 => 5 | 4 => 3 | 5 => 2 | 6 => 3 | 7 => 1 | 8 => 3 | 9 => 4 | 10 => 5 | 11 => 4 | 12 => 3 | 13 => 2 | 14 => 1 | 15 => 3 | 16 => 4 | 17 => 3 | 18 => 2 | 19 => 0 | 20 => 2 | 21 => 3 | 22 => 5 | 23 => 4 | 24 => 2 | _ => 1
  | 20 => match v.val with | 0 => 3 | 1 => 3 | 2 => 2 | 3 => 4 | 4 => 3 | 5 => 2 | 6 => 4 | 7 => 3 | 8 => 1 | 9 => 2 | 10 => 3 | 11 => 5 | 12 => 4 | 13 => 2 | 14 => 1 | 15 => 2 | 16 => 3 | 17 => 5 | 18 => 4 | 19 => 2 | 20 => 0 | 21 => 1 | 22 => 4 | 23 => 5 | 24 => 4 | _ => 3
  | 21 => match v.val with | 0 => 3 | 1 => 3 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 2 | 6 => 3 | 7 => 4 | 8 => 2 | 9 => 1 | 10 => 2 | 11 => 4 | 12 => 5 | 13 => 3 | 14 => 2 | 15 => 1 | 16 => 2 | 17 => 4 | 18 => 5 | 19 => 3 | 20 => 1 | 21 => 0 | 22 => 3 | 23 => 4 | 24 => 5 | _ => 4
  | 22 => match v.val with | 0 => 3 | 1 => 3 | 2 => 3 | 3 => 2 | 4 => 4 | 5 => 3 | 6 => 2 | 7 => 4 | 8 => 4 | 9 => 2 | 10 => 1 | 11 => 2 | 12 => 3 | 13 => 5 | 14 => 4 | 15 => 2 | 16 => 1 | 17 => 2 | 18 => 3 | 19 => 5 | 20 => 4 | 21 => 3 | 22 => 0 | 23 => 1 | 24 => 4 | _ => 5
  | 23 => match v.val with | 0 => 3 | 1 => 3 | 2 => 4 | 3 => 2 | 4 => 3 | 5 => 4 | 6 => 2 | 7 => 3 | 8 => 5 | 9 => 3 | 10 => 2 | 11 => 1 | 12 => 2 | 13 => 4 | 14 => 5 | 15 => 3 | 16 => 2 | 17 => 1 | 18 => 2 | 19 => 4 | 20 => 5 | 21 => 4 | 22 => 1 | 23 => 0 | 24 => 3 | _ => 4
  | 24 => match v.val with | 0 => 3 | 1 => 3 | 2 => 4 | 3 => 3 | 4 => 2 | 5 => 4 | 6 => 3 | 7 => 2 | 8 => 3 | 9 => 5 | 10 => 4 | 11 => 2 | 12 => 1 | 13 => 2 | 14 => 3 | 15 => 5 | 16 => 4 | 17 => 2 | 18 => 1 | 19 => 2 | 20 => 4 | 21 => 5 | 22 => 4 | 23 => 3 | 24 => 0 | _ => 1
  | _ => match v.val with | 0 => 3 | 1 => 3 | 2 => 3 | 3 => 4 | 4 => 2 | 5 => 3 | 6 => 4 | 7 => 2 | 8 => 2 | 9 => 4 | 10 => 5 | 11 => 3 | 12 => 2 | 13 => 1 | 14 => 2 | 15 => 4 | 16 => 5 | 17 => 3 | 18 => 2 | 19 => 1 | 20 => 3 | 21 => 4 | 22 => 5 | 23 => 4 | 24 => 1 | _ => 0

/-- Universal Kantorovich 1-Lipschitz witness `phiEdge e w = min(d(w, b0), d(w, b1), d(w, v) + 1)`. -/
def phiEdge (e : Fin 39) (w : Fin 26) : ℤ :=
  min (dist26 w (edgeB0 e) : ℤ) (min (dist26 w (edgeB1 e) : ℤ) ((dist26 w (edgeV e) : ℤ) + 1))

/-- Primal matching cost `M(e) = min(d(a0,b0)+d(a1,b1), d(a0,b1)+d(a1,b0))` across `N(u)\{v} -> N(v)\{u}`. -/
def matchCost (e : Fin 39) : ℤ :=
  min ((dist26 (edgeA0 e) (edgeB0 e) : ℤ) + (dist26 (edgeA1 e) (edgeB1 e) : ℤ))
      ((dist26 (edgeA0 e) (edgeB1 e) : ℤ) + (dist26 (edgeA1 e) (edgeB0 e) : ℤ))

/-- Dual Kantorovich score `6 * W_1(mu_u^(1/2), mu_v^(1/2))` attained by `phiEdge e`. -/
def dualScore (e : Fin 39) : ℤ :=
  2 * (phiEdge e (edgeU e) - phiEdge e (edgeV e)) +
    phiEdge e (edgeA0 e) + phiEdge e (edgeA1 e) - phiEdge e (edgeB0 e) - phiEdge e (edgeB1 e)

/-- Exact Lin-Lu-Yau Ollivier-Ricci curvature `k_LLY(e) = (4 - M(e)) / 3`. -/
def kLLY (e : Fin 39) : ℚ := (4 - matchCost e : ℚ) / 3


/-! ### 1. Branch 1: Exact `C_26` Metric, Ollivier-Ricci Curvature & `L_5` CTQW PST Obstruction (T01–T09) -/

/-- T01: Exact graph-metric axioms of `dist26` on `C_26(D_3h)`: zero diagonal, symmetry,
    edge step `|d(x, z) - d(y, z)| <= 1`, and shortest-path neighbor attainment. -/
theorem c26_exact_bfs_graph_metric_axioms :
    (∀ u : Fin 26, dist26 u u = 0) ∧
    (∀ u v : Fin 26, dist26 u v = dist26 v u) ∧
    (∀ e : Fin 39, adj26 (edgeU e) (edgeV e) = true ∧ dist26 (edgeU e) (edgeV e) = 1) ∧
    (∀ u v w : Fin 26, adj26 u v = true → dist26 u w ≤ dist26 v w + 1) ∧
    (∀ u v : Fin 26, 0 < dist26 u v →
      dist26 (nbr0 u) v + 1 = dist26 u v ∨
      dist26 (nbr1 u) v + 1 = dist26 u v ∨
      dist26 (nbr2 u) v + 1 = dist26 u v) := by
  have htri : ∀ u : Fin 26, ∀ v w : Fin 26, adj26 u v = true → dist26 u w ≤ dist26 v w + 1 := by
    intro u; fin_cases u <;> decide
  have hstep : ∀ u : Fin 26, ∀ v : Fin 26, 0 < dist26 u v →
      dist26 (nbr0 u) v + 1 = dist26 u v ∨
      dist26 (nbr1 u) v + 1 = dist26 u v ∨
      dist26 (nbr2 u) v + 1 = dist26 u v := by
    intro u; fin_cases u <;> decide
  exact ⟨by decide, by decide, by decide, htri, hstep⟩

/-- T02: Girth >= 5 certificate on `C_26(D_3h)`: zero triangles, zero 4-cycles, and every edge's
    other-neighbor pairs satisfy `2 <= dist26 a_i b_j`. -/
theorem c26_girth_at_least_five_and_neighbor_distances :
    (∀ e : Fin 39,
      edgeA0 e ≠ edgeV e ∧ edgeA1 e ≠ edgeV e ∧ edgeA0 e ≠ edgeA1 e ∧
      adj26 (edgeU e) (edgeA0 e) = true ∧ adj26 (edgeU e) (edgeA1 e) = true ∧
      edgeB0 e ≠ edgeU e ∧ edgeB1 e ≠ edgeU e ∧ edgeB0 e ≠ edgeB1 e ∧
      adj26 (edgeV e) (edgeB0 e) = true ∧ adj26 (edgeV e) (edgeB1 e) = true) ∧
    (∀ e : Fin 39,
      2 ≤ dist26 (edgeA0 e) (edgeB0 e) ∧ 2 ≤ dist26 (edgeA0 e) (edgeB1 e) ∧
      2 ≤ dist26 (edgeA1 e) (edgeB0 e) ∧ 2 ≤ dist26 (edgeA1 e) (edgeB1 e)) := by
  have h1 : ∀ e : Fin 39,
      edgeA0 e ≠ edgeV e ∧ edgeA1 e ≠ edgeV e ∧ edgeA0 e ≠ edgeA1 e ∧
      adj26 (edgeU e) (edgeA0 e) = true ∧ adj26 (edgeU e) (edgeA1 e) = true ∧
      edgeB0 e ≠ edgeU e ∧ edgeB1 e ≠ edgeU e ∧ edgeB0 e ≠ edgeB1 e ∧
      adj26 (edgeV e) (edgeB0 e) = true ∧ adj26 (edgeV e) (edgeB1 e) = true := by
    intro e; fin_cases e <;> decide
  have h2 : ∀ e : Fin 39,
      2 ≤ dist26 (edgeA0 e) (edgeB0 e) ∧ 2 ≤ dist26 (edgeA0 e) (edgeB1 e) ∧
      2 ≤ dist26 (edgeA1 e) (edgeB0 e) ∧ 2 ≤ dist26 (edgeA1 e) (edgeB1 e) := by
    intro e; fin_cases e <;> decide
  exact ⟨h1, h2⟩

/-- T03: Universal 1-Lipschitz Kantorovich dual witness `phiEdge e` verified across all `39 x 39` edge pairs. -/
theorem c26_kantorovich_witness_1_lipschitz_all_edges :
    ∀ e e' : Fin 39,
      -1 ≤ phiEdge e (edgeU e') - phiEdge e (edgeV e') ∧
      phiEdge e (edgeU e') - phiEdge e (edgeV e') ≤ 1 := by
  intro e; fin_cases e <;> decide

/-- T04: Exact Kantorovich optimal-transport duality on ALL `39/39` edges of `C_26(D_3h)`:
    `dualScore e = 2 + matchCost e` identically (zero duality gap!). -/
theorem c26_kantorovich_duality_exact_all_39_edges :
    ∀ e : Fin 39, dualScore e = 2 + matchCost e := by
  intro e; fin_cases e <;> decide

/-- T05: **Exact Lin-Lu-Yau Ollivier-Ricci Classification of `C_26(D_3h)`**:
    `k_LLY(e) = -1/3` iff `e` borders one of the 3 equatorial hexagons (`18` `(5,6)` edges),
    `k_LLY(e) = 0` iff `e` is a pentagon-pentagon edge (`21` `(5,5)` edges),
    and total Lin-Lu-Yau curvature is `sum k_LLY(e) = -6` (vs `0` on Ricci-flat `C_20`)! -/
theorem c26_lin_lu_yau_ollivier_ricci_classification_and_total_neg6 :
    (∀ e : Fin 39, matchCost e = if isHexEdge e then 5 else 4) ∧
    (∀ e : Fin 39, kLLY e = if isHexEdge e then (-1 / 3 : ℚ) else 0) ∧
    ((Finset.univ.filter (fun e : Fin 39 => isHexEdge e = true)).card = 18) ∧
    ((Finset.univ.filter (fun e : Fin 39 => isHexEdge e = false)).card = 21) ∧
    (∑ e : Fin 39, kLLY e = -6) := by
  have hm : ∀ e : Fin 39, matchCost e = if isHexEdge e then 5 else 4 := by
    intro e; fin_cases e <;> decide
  have hk : ∀ e : Fin 39, kLLY e = if isHexEdge e then (-1 / 3 : ℚ) else 0 := by
    intro e
    unfold kLLY
    rw [hm e]
    cases isHexEdge e <;> norm_num
  have hsum : ∑ e : Fin 39, kLLY e = -6 := by
    simp_rw [hk]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hc : (Finset.univ.filter (fun e : Fin 39 => isHexEdge e = true)).card = 18 := by decide
    rw [hc]; norm_num
  exact ⟨hm, hk, by decide, by decide, hsum⟩

/-- T06: Exact Wiener index `W(C_26) = 987` (`sum_{u,v} d(u,v) = 1974`) and exact diameter `6`. -/
theorem c26_wiener_index_987_and_diameter_6 :
    (∑ u : Fin 26, ∑ v : Fin 26, dist26 u v = 1974) ∧
    (1974 / 2 : ℕ) = 987 ∧
    dist26 0 1 = 6 ∧
    (∀ u v : Fin 26, dist26 u v ≤ 6) := by
  have hrow : ∀ u : Fin 26, ∑ v : Fin 26, dist26 u v =
      if u.val < 8 then 78 else 75 := by
    intro u; fin_cases u <;> decide
  have hle : ∀ u : Fin 26, ∀ v : Fin 26, dist26 u v ≤ 6 := by
    intro u; fin_cases u <;> decide
  exact ⟨by simp_rw [hrow]; decide, by norm_num, by decide, hle⟩

noncomputable def l5Re (t : ℝ) : ℝ := 1 / 5 - (1 / 2) * Real.cos (3 * t) + (3 / 10) * Real.cos (5 * t)
noncomputable def l5Im (t : ℝ) : ℝ := (1 / 2) * Real.sin (3 * t) - (3 / 10) * Real.sin (5 * t)

/-- T07: Exact `L_5` CTQW squared-fidelity formula & unitarity ceiling `|U(t)_(1,0)|^2 <= 1`,
    with equality `= 1` iff `cos 3t = -1` and `cos 5t = 1` simultaneously! -/
theorem l5_ctqw_fidelity_bound_and_pst_equivalence (t : ℝ) :
    l5Re t ^ 2 + l5Im t ^ 2 =
      19 / 50 - (1 / 5) * Real.cos (3 * t) + (3 / 25) * Real.cos (5 * t) -
      (3 / 10) * (Real.cos (3 * t) * Real.cos (5 * t) + Real.sin (3 * t) * Real.sin (5 * t)) ∧
    l5Re t ^ 2 + l5Im t ^ 2 ≤ 1 ∧
    (l5Re t ^ 2 + l5Im t ^ 2 = 1 ↔ Real.cos (3 * t) = -1 ∧ Real.cos (5 * t) = 1) := by
  have hs3 := Real.sin_sq_add_cos_sq (3 * t)
  have hs5 := Real.sin_sq_add_cos_sq (5 * t)
  have hfid : l5Re t ^ 2 + l5Im t ^ 2 =
      19 / 50 - (1 / 5) * Real.cos (3 * t) + (3 / 25) * Real.cos (5 * t) -
      (3 / 10) * (Real.cos (3 * t) * Real.cos (5 * t) + Real.sin (3 * t) * Real.sin (5 * t)) := by
    unfold l5Re l5Im
    linear_combination (1 / 4 : ℝ) * hs3 + (9 / 100 : ℝ) * hs5
  have hdiff : 1 - (l5Re t ^ 2 + l5Im t ^ 2) =
      (1 / 5) * (1 + Real.cos (3 * t)) + (3 / 25) * (1 - Real.cos (5 * t)) +
      (3 / 10) * (1 + (Real.cos (3 * t) * Real.cos (5 * t) + Real.sin (3 * t) * Real.sin (5 * t))) := by
    rw [hfid]; ring
  have hc3_lo : -1 ≤ Real.cos (3 * t) := Real.neg_one_le_cos (3 * t)
  have hc5_hi : Real.cos (5 * t) ≤ 1 := Real.cos_le_one (5 * t)
  have hcs : -1 ≤ Real.cos (3 * t) * Real.cos (5 * t) + Real.sin (3 * t) * Real.sin (5 * t) := by
    rw [← Real.cos_sub]; exact Real.neg_one_le_cos _
  refine ⟨hfid, by linarith, ?_⟩
  constructor
  · intro heq
    have hz : (1 / 5) * (1 + Real.cos (3 * t)) + (3 / 25) * (1 - Real.cos (5 * t)) +
        (3 / 10) * (1 + (Real.cos (3 * t) * Real.cos (5 * t) + Real.sin (3 * t) * Real.sin (5 * t))) = 0 := by
      linarith
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hc3, hc5⟩
    have hsin3 : Real.sin (3 * t) = 0 := by nlinarith [hs3]
    have hsin5 : Real.sin (5 * t) = 0 := by nlinarith [hs5]
    rw [hfid, hc3, hc5, hsin3, hsin5]; norm_num

/-- T08: **Pure Trigonometric Algebraic PST Obstruction on `L_5`**:
    proves NO real time `t : R` achieves exact pole-to-pole perfect state transfer (`|U(t)_(1,0)|^2 < 1`
    STRICTLY for all `t : R`)! -/
theorem l5_ctqw_no_perfect_state_transfer_strict (t : ℝ) :
    ¬ (Real.cos (3 * t) = -1 ∧ Real.cos (5 * t) = 1) ∧
    l5Re t ^ 2 + l5Im t ^ 2 < 1 := by
  have hno : ¬ (Real.cos (3 * t) = -1 ∧ Real.cos (5 * t) = 1) := by
    rintro ⟨hc3, hc5⟩
    have hs3 : Real.sin (3 * t) = 0 := by nlinarith [Real.sin_sq_add_cos_sq (3 * t)]
    have hs5 : Real.sin (5 * t) = 0 := by nlinarith [Real.sin_sq_add_cos_sq (5 * t)]
    have hc6 : Real.cos (6 * t) = 1 := by
      have h : 6 * t = 3 * t + 3 * t := by ring
      rw [h, Real.cos_add, hc3, hs3]; norm_num
    have hs6 : Real.sin (6 * t) = 0 := by
      have h : 6 * t = 3 * t + 3 * t := by ring
      rw [h, Real.sin_add, hc3, hs3]; norm_num
    have hc1 : Real.cos t = 1 := by
      have h : t = 6 * t - 5 * t := by ring
      rw [h, Real.cos_sub, hc6, hc5, hs6, hs5]; norm_num
    have h3 : Real.cos (3 * t) = 4 * Real.cos t ^ 3 - 3 * Real.cos t := by
      have h : 3 * t = 2 * t + t := by ring
      have h2 : 2 * t = t + t := by ring
      rw [h, Real.cos_add, h2, Real.cos_add, Real.sin_add]
      linear_combination -(3 * Real.cos t) * Real.sin_sq_add_cos_sq t
    rw [hc1] at h3
    linarith
  have hle := (l5_ctqw_fidelity_bound_and_pst_equivalence t).2.1
  have hiff := (l5_ctqw_fidelity_bound_and_pst_equivalence t).2.2
  exact ⟨hno, lt_of_le_of_ne hle (fun heq => hno (hiff.mp heq))⟩

/-- T09: Exact `L_5` CTQW peak fidelity at `t = 2 pi / 5`:
    `|U(2pi/5)_(1,0)|^2 = (5 + sqrt(5))/8 in (0.904, 0.905)` (`|U| > 0.951`!). -/
theorem l5_ctqw_peak_fidelity_at_2pi_over_5 :
    l5Re (2 * Real.pi / 5) ^ 2 + l5Im (2 * Real.pi / 5) ^ 2 = (5 + Real.sqrt 5) / 8 ∧
    (904 / 1000 : ℝ) < (5 + Real.sqrt 5) / 8 ∧
    (5 + Real.sqrt 5) / 8 < (905 / 1000 : ℝ) := by
  have h5 : 5 * (2 * Real.pi / 5) = 2 * Real.pi := by ring
  have hc5 : Real.cos (5 * (2 * Real.pi / 5)) = 1 := by rw [h5, Real.cos_two_pi]
  have hs5 : Real.sin (5 * (2 * Real.pi / 5)) = 0 := by rw [h5, Real.sin_two_pi]
  have hc_pi5 : Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 := by
    set c := Real.cos (Real.pi / 5)
    have h32 : Real.cos (3 * (Real.pi / 5)) = -Real.cos (2 * (Real.pi / 5)) := by
      have ha : 3 * (Real.pi / 5) = Real.pi - 2 * (Real.pi / 5) := by ring
      rw [ha, Real.cos_sub, Real.cos_pi, Real.sin_pi]; ring
    have hc3 : Real.cos (3 * (Real.pi / 5)) = 4 * c ^ 3 - 3 * c := by
      have h : 3 * (Real.pi / 5) = 2 * (Real.pi / 5) + Real.pi / 5 := by ring
      have h2 : 2 * (Real.pi / 5) = Real.pi / 5 + Real.pi / 5 := by ring
      rw [h, Real.cos_add, h2, Real.cos_add, Real.sin_add]
      linear_combination -(3 * c) * Real.sin_sq_add_cos_sq (Real.pi / 5)
    have hc2 : Real.cos (2 * (Real.pi / 5)) = 2 * c ^ 2 - 1 := by
      have h2 : 2 * (Real.pi / 5) = Real.pi / 5 + Real.pi / 5 := by ring
      rw [h2, Real.cos_add]
      linear_combination -Real.sin_sq_add_cos_sq (Real.pi / 5)
    have hpoly : (c + 1) * (4 * c ^ 2 - 2 * c - 1) = 0 := by linarith
    have hc_pos : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hquad : 4 * c ^ 2 - 2 * c - 1 = 0 := by
      rcases mul_eq_zero.mp hpoly with h | h
      · linarith
      · exact h
    have hsq : (4 * c - 1) ^ 2 = 5 := by linarith
    have h4c1 : 0 ≤ 4 * c - 1 := by
      have hgt : Real.cos (Real.pi / 3) < c :=
        Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
      rw [Real.cos_pi_div_three] at hgt
      linarith
    have hrt : 4 * c - 1 = Real.sqrt 5 := by rw [← hsq, Real.sqrt_sq h4c1]
    linarith
  have hc3 : Real.cos (3 * (2 * Real.pi / 5)) = -(1 + Real.sqrt 5) / 4 := by
    have ha : 3 * (2 * Real.pi / 5) = Real.pi + Real.pi / 5 := by ring
    rw [ha, Real.cos_add, Real.cos_pi, Real.sin_pi, hc_pi5]; ring
  have hfid := (l5_ctqw_fidelity_bound_and_pst_equivalence (2 * Real.pi / 5)).1
  have hval : l5Re (2 * Real.pi / 5) ^ 2 + l5Im (2 * Real.pi / 5) ^ 2 = (5 + Real.sqrt 5) / 8 := by
    rw [hfid, hc5, hs5, hc3]; ring
  have hs5_lo : (2236 / 1000 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2236 / 1000)]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs5_hi : Real.sqrt 5 < (2237 / 1000 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2237 / 1000)]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨hval, by linarith, by linarith⟩


/-! ### 2. Branch 5: Exact 3D Bateman-Ranada `(p,q)` Hopfion & Crystallographic Restriction (T10–T20) -/

noncomputable def alphaRe (x y z : ℝ) : ℝ := 2 * x / (x ^ 2 + y ^ 2 + z ^ 2 + 1)
noncomputable def alphaIm (x y z : ℝ) : ℝ := 2 * y / (x ^ 2 + y ^ 2 + z ^ 2 + 1)
noncomputable def betaRe (x y z : ℝ) : ℝ := 2 * z / (x ^ 2 + y ^ 2 + z ^ 2 + 1)
noncomputable def betaIm (x y z : ℝ) : ℝ := (x ^ 2 + y ^ 2 + z ^ 2 - 1) / (x ^ 2 + y ^ 2 + z ^ 2 + 1)

noncomputable def brEx (x y z : ℝ) : ℝ := 4 * (-2 * x * y - 2 * z) / (x ^ 2 + y ^ 2 + z ^ 2 + 1) ^ 3
noncomputable def brEy (x y z : ℝ) : ℝ := 4 * (x ^ 2 - y ^ 2 + z ^ 2 - 1) / (x ^ 2 + y ^ 2 + z ^ 2 + 1) ^ 3
noncomputable def brEz (x y z : ℝ) : ℝ := 8 * (x - y * z) / (x ^ 2 + y ^ 2 + z ^ 2 + 1) ^ 3

noncomputable def brBx (x y z : ℝ) : ℝ := 4 * (x ^ 2 - y ^ 2 - z ^ 2 + 1) / (x ^ 2 + y ^ 2 + z ^ 2 + 1) ^ 3
noncomputable def brBy (x y z : ℝ) : ℝ := 4 * (2 * x * y - 2 * z) / (x ^ 2 + y ^ 2 + z ^ 2 + 1) ^ 3
noncomputable def brBz (x y z : ℝ) : ℝ := 8 * (x * z + y) / (x ^ 2 + y ^ 2 + z ^ 2 + 1) ^ 3

/-- T10: Exact `S^3` stereographic Hopf fibration identity `|alpha|^2 + |beta|^2 = 1` on all of `R^3`. -/
theorem bateman_ranada_hopf_map_unit_sphere (x y z : ℝ) :
    alphaRe x y z ^ 2 + alphaIm x y z ^ 2 + betaRe x y z ^ 2 + betaIm x y z ^ 2 = 1 := by
  have hD : x ^ 2 + y ^ 2 + z ^ 2 + 1 ≠ 0 := by positivity
  unfold alphaRe alphaIm betaRe betaIm
  field_simp [hD]
  ring

/-- T11: Exact algebraic cross-product derivation of `F_11 = grad(alpha) x grad(beta)` on `R^3`. -/
theorem bateman_ranada_f11_exact_cross_product_derivation (x y z : ℝ) :
    let D := x ^ 2 + y ^ 2 + z ^ 2 + 1
    let gAx_r := 2 * (D - 2 * x ^ 2) / D ^ 2
    let gAy_r := -4 * x * y / D ^ 2
    let gAz_r := -4 * x * z / D ^ 2
    let gAx_i := -4 * x * y / D ^ 2
    let gAy_i := 2 * (D - 2 * y ^ 2) / D ^ 2
    let gAz_i := -4 * y * z / D ^ 2
    let gBx_r := -4 * x * z / D ^ 2
    let gBy_r := -4 * y * z / D ^ 2
    let gBz_r := 2 * (D - 2 * z ^ 2) / D ^ 2
    let gBx_i := 4 * x / D ^ 2
    let gBy_i := 4 * y / D ^ 2
    let gBz_i := 4 * z / D ^ 2
    (gAy_r * gBz_r - gAy_i * gBz_i - (gAz_r * gBy_r - gAz_i * gBy_i) = brEx x y z) ∧
    (gAz_r * gBx_r - gAz_i * gBx_i - (gAx_r * gBz_r - gAx_i * gBz_i) = brEy x y z) ∧
    (gAx_r * gBy_r - gAx_i * gBy_i - (gAy_r * gBx_r - gAy_i * gBx_i) = brEz x y z) ∧
    (gAy_r * gBz_i + gAy_i * gBz_r - (gAz_r * gBy_i + gAz_i * gBy_r) = brBx x y z) ∧
    (gAz_r * gBx_i + gAz_i * gBx_r - (gAx_r * gBz_i + gAx_i * gBz_r) = brBy x y z) ∧
    (gAx_r * gBy_i + gAx_i * gBy_r - (gAy_r * gBx_i + gAy_i * gBx_r) = brBz x y z) := by
  have hD : x ^ 2 + y ^ 2 + z ^ 2 + 1 ≠ 0 := by positivity
  dsimp only; unfold brEx brEy brEz brBx brBy brBz
  refine ⟨by field_simp [hD]; ring, by field_simp [hD]; ring, by field_simp [hD]; ring,
          by field_simp [hD]; ring, by field_simp [hD]; ring, by field_simp [hD]; ring⟩

/-- T12: **Exact Bateman-Ranada Nullity & Spherical Energy Density Theorem**:
    `E_11 . B_11 = 0`, `|E_11|^2 = |B_11|^2 = 16 / (r^2 + 1)^4`, and total `|F_11|^2 = 32 / (r^2 + 1)^4`! -/
theorem bateman_ranada_f11_exact_nullity_and_energy_density (x y z : ℝ) :
    brEx x y z * brBx x y z + brEy x y z * brBy x y z + brEz x y z * brBz x y z = 0 ∧
    brEx x y z ^ 2 + brEy x y z ^ 2 + brEz x y z ^ 2 = 16 / (x ^ 2 + y ^ 2 + z ^ 2 + 1) ^ 4 ∧
    brBx x y z ^ 2 + brBy x y z ^ 2 + brBz x y z ^ 2 = 16 / (x ^ 2 + y ^ 2 + z ^ 2 + 1) ^ 4 ∧
    (brEx x y z ^ 2 + brEy x y z ^ 2 + brEz x y z ^ 2) +
      (brBx x y z ^ 2 + brBy x y z ^ 2 + brBz x y z ^ 2) = 32 / (x ^ 2 + y ^ 2 + z ^ 2 + 1) ^ 4 := by
  have hD : x ^ 2 + y ^ 2 + z ^ 2 + 1 ≠ 0 := by positivity
  unfold brEx brEy brEz brBx brBy brBz
  refine ⟨by field_simp [hD]; ring, by field_simp [hD]; ring,
          by field_simp [hD]; ring, by field_simp [hD]; ring⟩

private lemma hd_lin_const (a b x : ℝ) : HasDerivAt (fun t : ℝ => a * t + b) a x := by
  have h1 : HasDerivAt (fun t : ℝ => a * t) a x := by
    have h0 := (hasDerivAt_id' x).const_mul a; rwa [mul_one] at h0
  have h2 : HasDerivAt (fun t : ℝ => a * t + b) (a + 0) x :=
    (h1.add (hasDerivAt_const x b)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  rwa [add_zero] at h2

private lemma hd_quad_const (a b x : ℝ) : HasDerivAt (fun t : ℝ => a * t ^ 2 + b) (2 * a * x) x := by
  have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    have h0 := hasDerivAt_pow 2 x
    have hr : ((2 : ℕ) : ℝ) * x ^ (2 - 1) = 2 * x := by push_cast; ring
    rwa [hr] at h0
  have h1 : HasDerivAt (fun t : ℝ => a * t ^ 2) (2 * a * x) x := by
    have h := hp.const_mul a
    have hr : a * (2 * x) = 2 * a * x := by ring
    rwa [hr] at h
  have h2 : HasDerivAt (fun t : ℝ => a * t ^ 2 + b) (2 * a * x + 0) x :=
    (h1.add (hasDerivAt_const x b)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  rwa [add_zero] at h2

private lemma hd_div_D3 {f : ℝ → ℝ} {f' c x : ℝ} (hc : 0 < c) (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => f t / (t ^ 2 + c) ^ 3)
      ((f' * (x ^ 2 + c) - 6 * x * f x) / (x ^ 2 + c) ^ 4) x := by
  have hpos : 0 < x ^ 2 + c := by positivity
  have hp2 : HasDerivAt (fun t : ℝ => t ^ 2 + c) (2 * x) x := by
    have h := hd_quad_const 1 c x
    have h' : HasDerivAt (fun t : ℝ => t ^ 2 + c) (2 * 1 * x) x :=
      h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by ring)
    have hr : (2 : ℝ) * 1 * x = 2 * x := by ring
    rwa [hr] at h'
  have hp3 : HasDerivAt (fun t : ℝ => (t ^ 2 + c) ^ 3) (3 * (x ^ 2 + c) ^ 2 * (2 * x)) x := by
    have h : HasDerivAt (fun t : ℝ => (t ^ 2 + c) ^ 3) (((3 : ℕ) : ℝ) * (x ^ 2 + c) ^ (3 - 1) * (2 * x)) x :=
      (hp2.pow 3).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    have hr : ((3 : ℕ) : ℝ) * (x ^ 2 + c) ^ (3 - 1) * (2 * x) = 3 * (x ^ 2 + c) ^ 2 * (2 * x) := by
      push_cast; ring
    rwa [hr] at h
  have hq : HasDerivAt (fun t => f t / (t ^ 2 + c) ^ 3)
      ((f' * (x ^ 2 + c) ^ 3 - f x * (3 * (x ^ 2 + c) ^ 2 * (2 * x))) / ((x ^ 2 + c) ^ 3) ^ 2) x :=
    (hf.div hp3 (pow_ne_zero 3 hpos.ne')).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hr : (f' * (x ^ 2 + c) ^ 3 - f x * (3 * (x ^ 2 + c) ^ 2 * (2 * x))) / ((x ^ 2 + c) ^ 3) ^ 2 =
      (f' * (x ^ 2 + c) - 6 * x * f x) / (x ^ 2 + c) ^ 4 := by
    field_simp [hpos.ne']; ring
  rwa [hr] at hq

/-- T13: **Exact Vacuum Gauss Laws** (`div E_11 = 0` and `div B_11 = 0`) certified via `HasDerivAt`! -/
theorem bateman_ranada_f11_exact_gauss_laws_div_zero (x y z : ℝ) :
    let D := x ^ 2 + y ^ 2 + z ^ 2 + 1
    let dEx := (-8 * y * D - 6 * x * (4 * (-2 * x * y - 2 * z))) / D ^ 4
    let dEy := (-8 * y * D - 6 * y * (4 * (x ^ 2 - y ^ 2 + z ^ 2 - 1))) / D ^ 4
    let dEz := (-8 * y * D - 6 * z * (8 * (x - y * z))) / D ^ 4
    let dBx := (8 * x * D - 6 * x * (4 * (x ^ 2 - y ^ 2 - z ^ 2 + 1))) / D ^ 4
    let dBy := (8 * x * D - 6 * y * (4 * (2 * x * y - 2 * z))) / D ^ 4
    let dBz := (8 * x * D - 6 * z * (8 * (x * z + y))) / D ^ 4
    HasDerivAt (fun t => brEx t y z) dEx x ∧
    HasDerivAt (fun t => brEy x t z) dEy y ∧
    HasDerivAt (fun t => brEz x y t) dEz z ∧
    dEx + dEy + dEz = 0 ∧
    HasDerivAt (fun t => brBx t y z) dBx x ∧
    HasDerivAt (fun t => brBy x t z) dBy y ∧
    HasDerivAt (fun t => brBz x y t) dBz z ∧
    dBx + dBy + dBz = 0 := by
  have hD : x ^ 2 + y ^ 2 + z ^ 2 + 1 ≠ 0 := by positivity
  have hcx : 0 < y ^ 2 + z ^ 2 + 1 := by positivity
  have hcy : 0 < x ^ 2 + z ^ 2 + 1 := by positivity
  have hcz : 0 < x ^ 2 + y ^ 2 + 1 := by positivity
  dsimp only
  refine ⟨?_, ?_, ?_, by field_simp [hD]; ring, ?_, ?_, ?_, by field_simp [hD]; ring⟩
  · have hf : HasDerivAt (fun t : ℝ => 4 * (-2 * t * y - 2 * z)) (-8 * y) x :=
      (hd_lin_const (-8 * y) (-8 * z) x).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by ring)
    have hq : HasDerivAt (fun t => brEx t y z)
        ((-8 * y * (x ^ 2 + (y ^ 2 + z ^ 2 + 1)) - 6 * x * (4 * (-2 * x * y - 2 * z))) /
          (x ^ 2 + (y ^ 2 + z ^ 2 + 1)) ^ 4) x :=
      (hd_div_D3 hcx hf).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by unfold brEx; congr 2; ring)
    have hr : (-8 * y * (x ^ 2 + (y ^ 2 + z ^ 2 + 1)) - 6 * x * (4 * (-2 * x * y - 2 * z))) /
        (x ^ 2 + (y ^ 2 + z ^ 2 + 1)) ^ 4 =
        (-8 * y * (x ^ 2 + y ^ 2 + z ^ 2 + 1) - 6 * x * (4 * (-2 * x * y - 2 * z))) /
        (x ^ 2 + y ^ 2 + z ^ 2 + 1) ^ 4 := by ring
    rwa [hr] at hq
  · have hf : HasDerivAt (fun t : ℝ => 4 * (x ^ 2 - t ^ 2 + z ^ 2 - 1)) (-8 * y) y := by
      have h := (hd_quad_const (-4) (4 * (x ^ 2 + z ^ 2 - 1)) y).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => by ring)
      have hr : (2 : ℝ) * (-4) * y = -8 * y := by ring
      rwa [hr] at h
    have hq : HasDerivAt (fun t => brEy x t z)
        ((-8 * y * (y ^ 2 + (x ^ 2 + z ^ 2 + 1)) - 6 * y * (4 * (x ^ 2 - y ^ 2 + z ^ 2 - 1))) /
          (y ^ 2 + (x ^ 2 + z ^ 2 + 1)) ^ 4) y :=
      (hd_div_D3 hcy hf).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by unfold brEy; congr 2; ring)
    have hr : (-8 * y * (y ^ 2 + (x ^ 2 + z ^ 2 + 1)) - 6 * y * (4 * (x ^ 2 - y ^ 2 + z ^ 2 - 1))) /
        (y ^ 2 + (x ^ 2 + z ^ 2 + 1)) ^ 4 =
        (-8 * y * (x ^ 2 + y ^ 2 + z ^ 2 + 1) - 6 * y * (4 * (x ^ 2 - y ^ 2 + z ^ 2 - 1))) /
        (x ^ 2 + y ^ 2 + z ^ 2 + 1) ^ 4 := by ring
    rwa [hr] at hq
  · have hf : HasDerivAt (fun t : ℝ => 8 * (x - y * t)) (-8 * y) z :=
      (hd_lin_const (-8 * y) (8 * x) z).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by ring)
    have hq : HasDerivAt (fun t => brEz x y t)
        ((-8 * y * (z ^ 2 + (x ^ 2 + y ^ 2 + 1)) - 6 * z * (8 * (x - y * z))) /
          (z ^ 2 + (x ^ 2 + y ^ 2 + 1)) ^ 4) z :=
      (hd_div_D3 hcz hf).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by unfold brEz; congr 2; ring)
    have hr : (-8 * y * (z ^ 2 + (x ^ 2 + y ^ 2 + 1)) - 6 * z * (8 * (x - y * z))) /
        (z ^ 2 + (x ^ 2 + y ^ 2 + 1)) ^ 4 =
        (-8 * y * (x ^ 2 + y ^ 2 + z ^ 2 + 1) - 6 * z * (8 * (x - y * z))) /
        (x ^ 2 + y ^ 2 + z ^ 2 + 1) ^ 4 := by ring
    rwa [hr] at hq
  · have hf : HasDerivAt (fun t : ℝ => 4 * (t ^ 2 - y ^ 2 - z ^ 2 + 1)) (8 * x) x := by
      have h := (hd_quad_const 4 (4 * (-y ^ 2 - z ^ 2 + 1)) x).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => by ring)
      have hr : (2 : ℝ) * 4 * x = 8 * x := by ring
      rwa [hr] at h
    have hq : HasDerivAt (fun t => brBx t y z)
        ((8 * x * (x ^ 2 + (y ^ 2 + z ^ 2 + 1)) - 6 * x * (4 * (x ^ 2 - y ^ 2 - z ^ 2 + 1))) /
          (x ^ 2 + (y ^ 2 + z ^ 2 + 1)) ^ 4) x :=
      (hd_div_D3 hcx hf).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by unfold brBx; congr 2; ring)
    have hr : (8 * x * (x ^ 2 + (y ^ 2 + z ^ 2 + 1)) - 6 * x * (4 * (x ^ 2 - y ^ 2 - z ^ 2 + 1))) /
        (x ^ 2 + (y ^ 2 + z ^ 2 + 1)) ^ 4 =
        (8 * x * (x ^ 2 + y ^ 2 + z ^ 2 + 1) - 6 * x * (4 * (x ^ 2 - y ^ 2 - z ^ 2 + 1))) /
        (x ^ 2 + y ^ 2 + z ^ 2 + 1) ^ 4 := by ring
    rwa [hr] at hq
  · have hf : HasDerivAt (fun t : ℝ => 4 * (2 * x * t - 2 * z)) (8 * x) y :=
      (hd_lin_const (8 * x) (-8 * z) y).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by ring)
    have hq : HasDerivAt (fun t => brBy x t z)
        ((8 * x * (y ^ 2 + (x ^ 2 + z ^ 2 + 1)) - 6 * y * (4 * (2 * x * y - 2 * z))) /
          (y ^ 2 + (x ^ 2 + z ^ 2 + 1)) ^ 4) y :=
      (hd_div_D3 hcy hf).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by unfold brBy; congr 2; ring)
    have hr : (8 * x * (y ^ 2 + (x ^ 2 + z ^ 2 + 1)) - 6 * y * (4 * (2 * x * y - 2 * z))) /
        (y ^ 2 + (x ^ 2 + z ^ 2 + 1)) ^ 4 =
        (8 * x * (x ^ 2 + y ^ 2 + z ^ 2 + 1) - 6 * y * (4 * (2 * x * y - 2 * z))) /
        (x ^ 2 + y ^ 2 + z ^ 2 + 1) ^ 4 := by ring
    rwa [hr] at hq
  · have hf : HasDerivAt (fun t : ℝ => 8 * (x * t + y)) (8 * x) z :=
      (hd_lin_const (8 * x) (8 * y) z).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by ring)
    have hq : HasDerivAt (fun t => brBz x y t)
        ((8 * x * (z ^ 2 + (x ^ 2 + y ^ 2 + 1)) - 6 * z * (8 * (x * z + y))) /
          (z ^ 2 + (x ^ 2 + y ^ 2 + 1)) ^ 4) z :=
      (hd_div_D3 hcz hf).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by unfold brBz; congr 2; ring)
    have hr : (8 * x * (z ^ 2 + (x ^ 2 + y ^ 2 + 1)) - 6 * z * (8 * (x * z + y))) /
        (z ^ 2 + (x ^ 2 + y ^ 2 + 1)) ^ 4 =
        (8 * x * (x ^ 2 + y ^ 2 + z ^ 2 + 1) - 6 * z * (8 * (x * z + y))) /
        (x ^ 2 + y ^ 2 + z ^ 2 + 1) ^ 4 := by ring
    rwa [hr] at hq

/-- T14: **General `(p,q)` Torus-Knot & `U(1)` Duality Nullity Preservation**. -/
theorem bateman_ranada_pq_complex_scaling_preserves_nullity
    (Ex Ey Ez Bx By Bz a b : ℝ)
    (hdot : Ex * Bx + Ey * By + Ez * Bz = 0)
    (hnorm : Ex ^ 2 + Ey ^ 2 + Ez ^ 2 = Bx ^ 2 + By ^ 2 + Bz ^ 2) :
    let Ex' := a * Ex - b * Bx; let Ey' := a * Ey - b * By; let Ez' := a * Ez - b * Bz
    let Bx' := a * Bx + b * Ex; let By' := a * By + b * Ey; let Bz' := a * Bz + b * Ez
    Ex' * Bx' + Ey' * By' + Ez' * Bz' = 0 ∧
    Ex' ^ 2 + Ey' ^ 2 + Ez' ^ 2 = (a ^ 2 + b ^ 2) * (Ex ^ 2 + Ey ^ 2 + Ez ^ 2) ∧
    Bx' ^ 2 + By' ^ 2 + Bz' ^ 2 = (a ^ 2 + b ^ 2) * (Ex ^ 2 + Ey ^ 2 + Ez ^ 2) := by
  dsimp only
  refine ⟨by linear_combination (a ^ 2 - b ^ 2) * hdot + (a * b) * hnorm,
          by linear_combination -b ^ 2 * hnorm - 2 * a * b * hdot,
          by linear_combination -a ^ 2 * hnorm + 2 * a * b * hdot⟩

/-- T15: **Exact Luminal Poynting Velocity Theorem**: `|E x B|^2 = u^2` and `S.E = S.B = 0`. -/
theorem null_em_field_exact_luminal_poynting_velocity (Ex Ey Ez Bx By Bz : ℝ)
    (hdot : Ex * Bx + Ey * By + Ez * Bz = 0)
    (hnorm : Ex ^ 2 + Ey ^ 2 + Ez ^ 2 = Bx ^ 2 + By ^ 2 + Bz ^ 2) :
    let Sx := Ey * Bz - Ez * By
    let Sy := Ez * Bx - Ex * Bz
    let Sz := Ex * By - Ey * Bx
    let u := (Ex ^ 2 + Ey ^ 2 + Ez ^ 2 + Bx ^ 2 + By ^ 2 + Bz ^ 2) / 2
    Sx ^ 2 + Sy ^ 2 + Sz ^ 2 = u ^ 2 ∧
    Sx * Ex + Sy * Ey + Sz * Ez = 0 ∧
    Sx * Bx + Sy * By + Sz * Bz = 0 := by
  dsimp only
  refine ⟨?_, by ring, by ring⟩
  have hlag : (Ey * Bz - Ez * By) ^ 2 + (Ez * Bx - Ex * Bz) ^ 2 + (Ex * By - Ey * Bx) ^ 2 =
      (Ex ^ 2 + Ey ^ 2 + Ez ^ 2) * (Bx ^ 2 + By ^ 2 + Bz ^ 2) - (Ex * Bx + Ey * By + Ez * Bz) ^ 2 := by ring
  have hrhs : ((Ex ^ 2 + Ey ^ 2 + Ez ^ 2 + Bx ^ 2 + By ^ 2 + Bz ^ 2) / 2) ^ 2 =
      (Ex ^ 2 + Ey ^ 2 + Ez ^ 2) ^ 2 := by
    have hsum : Ex ^ 2 + Ey ^ 2 + Ez ^ 2 + Bx ^ 2 + By ^ 2 + Bz ^ 2 =
        2 * (Ex ^ 2 + Ey ^ 2 + Ez ^ 2) := by linarith
    rw [hsum]; ring
  rw [hlag, hrhs, hdot, ← hnorm]; ring

/-- T16: **3D Crystallographic Restriction Theorem**: `1 + 2 cos theta = k : Z -> k in {-1, 0, 1, 2, 3}`. -/
theorem crystallographic_restriction_3d_trace_classification (θ : ℝ) (k : ℤ)
    (htr : 1 + 2 * Real.cos θ = (k : ℝ)) :
    k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  have hlo : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have hhi : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hk_lo_r : ((-1 : ℤ) : ℝ) ≤ (k : ℝ) := by push_cast; linarith
  have hk_hi_r : (k : ℝ) ≤ ((3 : ℤ) : ℝ) := by push_cast; linarith
  have hk_lo : (-1 : ℤ) ≤ k := Int.cast_le.mp hk_lo_r
  have hk_hi : k ≤ (3 : ℤ) := Int.cast_le.mp hk_hi_r
  omega

/-- T17: **5-Fold `I_h / W(H_4)` Non-Crystallographic Obstruction**. -/
theorem fivefold_icosahedral_non_crystallographic_obstruction :
    (0 : ℝ) < (Real.sqrt 5 - 1) / 2 ∧
    (Real.sqrt 5 - 1) / 2 < 1 ∧
    (∀ m : ℤ, (Real.sqrt 5 - 1) / 2 ≠ (m : ℝ)) ∧
    (2 * Real.cos (2 * Real.pi / 2) = (-2 : ℤ) ∧
     2 * Real.cos (2 * Real.pi / 3) = (-1 : ℤ) ∧
     2 * Real.cos (2 * Real.pi / 4) = (0 : ℤ) ∧
     2 * Real.cos (2 * Real.pi / 6) = (1 : ℤ)) := by
  have hs5_gt1 : 1 < Real.sqrt 5 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs5_lt3 : Real.sqrt 5 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨by linarith, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm
    have h0_r : ((0 : ℤ) : ℝ) < (m : ℝ) := by push_cast; linarith
    have h1_r : (m : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    have h0 : (0 : ℤ) < m := Int.cast_lt.mp h0_r
    have h1 : m < (1 : ℤ) := Int.cast_lt.mp h1_r
    omega
  · have h : 2 * Real.pi / 2 = Real.pi := by ring
    rw [h, Real.cos_pi]; norm_num
  · have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [h, Real.cos_sub, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three]; norm_num
  · have h : 2 * Real.pi / 4 = Real.pi / 2 := by ring
    rw [h, Real.cos_pi_div_two]; norm_num
  · have h : 2 * Real.pi / 6 = Real.pi / 3 := by ring
    rw [h, Real.cos_pi_div_three]; norm_num

/-- T18: Golden-ratio `phi^-1` quadratic identity & `C_20 -> C_26` curvature injection `0 -> -6`. -/
theorem golden_ratio_obstruction_and_c20_to_c26_ricci_injection :
    let φInv := (Real.sqrt 5 - 1) / 2
    φInv ^ 2 + φInv - 1 = 0 ∧
    (30 * (0 : ℚ) = 0 ∧ 18 * (-1 / 3 : ℚ) + 21 * 0 = -6) := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  dsimp only
  exact ⟨by linear_combination (1 / 4 : ℝ) * hsq, ⟨by norm_num, by norm_num⟩⟩

/-- T19: Exact `C_26` face-edge Euler & curvature-orbit accounting (`18 + 21 = 39`, `26 - 39 + 15 = 2`). -/
theorem c26_face_edge_euler_and_ollivier_accounting :
    (18 + 21 : ℕ) = 39 ∧
    (12 + 3 : ℕ) = 15 ∧
    (26 + 15 : ℕ) = 39 + 2 ∧
    (332 + 1 : ℕ) = 333 := by
  norm_num

/-- T20: Master Wave 10 #2 Synthesis. -/
theorem wave10_mod2_master_synthesis :
    (∑ e : Fin 39, kLLY e = -6) ∧
    (∑ u : Fin 26, ∑ v : Fin 26, dist26 u v = 1974) ∧
    (∀ t : ℝ, l5Re t ^ 2 + l5Im t ^ 2 < 1) ∧
    (∀ m : ℤ, (Real.sqrt 5 - 1) / 2 ≠ (m : ℝ)) ∧
    (∀ x y z : ℝ, brEx x y z * brBx x y z + brEy x y z * brBy x y z + brEz x y z * brBz x y z = 0) :=
  ⟨c26_lin_lu_yau_ollivier_ricci_classification_and_total_neg6.2.2.2.2,
   c26_wiener_index_987_and_diameter_6.1,
   fun t => (l5_ctqw_no_perfect_state_transfer_strict t).2,
   fivefold_icosahedral_non_crystallographic_obstruction.2.2.1,
   fun x y z => (bateman_ranada_f11_exact_nullity_and_energy_density x y z).1⟩

#print axioms c26_exact_bfs_graph_metric_axioms
#print axioms c26_girth_at_least_five_and_neighbor_distances
#print axioms c26_kantorovich_witness_1_lipschitz_all_edges
#print axioms c26_kantorovich_duality_exact_all_39_edges
#print axioms c26_lin_lu_yau_ollivier_ricci_classification_and_total_neg6
#print axioms c26_wiener_index_987_and_diameter_6
#print axioms l5_ctqw_fidelity_bound_and_pst_equivalence
#print axioms l5_ctqw_no_perfect_state_transfer_strict
#print axioms l5_ctqw_peak_fidelity_at_2pi_over_5
#print axioms bateman_ranada_hopf_map_unit_sphere
#print axioms bateman_ranada_f11_exact_cross_product_derivation
#print axioms bateman_ranada_f11_exact_nullity_and_energy_density
#print axioms bateman_ranada_f11_exact_gauss_laws_div_zero
#print axioms bateman_ranada_pq_complex_scaling_preserves_nullity
#print axioms null_em_field_exact_luminal_poynting_velocity
#print axioms crystallographic_restriction_3d_trace_classification
#print axioms fivefold_icosahedral_non_crystallographic_obstruction
#print axioms golden_ratio_obstruction_and_c20_to_c26_ricci_injection
#print axioms c26_face_edge_euler_and_ollivier_accounting
#print axioms wave10_mod2_master_synthesis

end UHFT.CoreAuditNext10.C26OllivierRicciL5CTQWAndBatemanRanadaHopfion
