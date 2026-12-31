(* Questo documento fa parte della libreria digitale HELM (http://helm.cs.unibo.it)
   ed è distribuito ai sensi della licenza GNU GPL versione 2
*)

include "canale/albero/contesto.ma".
include "canale/notazione/introduzione.ma".

(* Introduzione *************************************************************)

rec definition intro (D) (U) on D: 𝕋 ≝
match D with
[ CM      ⇒ U
| CN x C  ⇒ (𝛌x.(intro C U))
| CAh C V ⇒ (intro C U)❨V❩
| CAs T C ⇒ T❨intro C U❩
| CL C    ⇒ (𝛌.(intro C U))
].

interpretation
  "introduzione (contesto)"
  'Introduzione D U = (intro D U).

(* Riscritture di base ******************************************************)

lemma intro_cm (U):
      U = ？❬U❭.
//
qed.

lemma intro_cn (C) (U) (x):
      (𝛌x.C❬U❭) = (𝛌x.C)❬U❭.
//
qed.

lemma intro_cah (C) (U) (V):
      C❬U❭❨V❩ = C❨V❩❬U❭.
//
qed.

lemma intro_cas (C) (U) (T):
      T❨C❬U❭❩ = T❨C❩❬U❭.
//
qed.

lemma intro_cl (C) (U):
      (𝛌.C❬U❭) = (𝛌.C)❬U❭.
//
qed.
