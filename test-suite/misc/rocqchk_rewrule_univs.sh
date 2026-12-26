#!/usr/bin/env bash

# rocqchk must refuse a rewrite rule whose replacement uses a universe level
# or a sort variable that its pattern does not bind. In each case forge.ml
# gives a rule that binds one variable the replacement of a rule that binds
# two and uses the second one.
# - level: level_one gets the replacement of level_two.
# - sort: sort_one gets the replacement of sort_two.
# In the opposite direction, the replacement only uses the first variable, so
# rocqchk must accept it: the refusals do not come from the forging itself.

set -e

. misc/rocqchk-delta-alias/forge-lib.sh
ROOT=RewruleUnivs
C=$D/rewrule-univs
F=$(forged_dir rewrule-univs)

rm -f "$C"/*.vo "$C"/*.vok "$C"/*.vos "$C"/*.glob
$coqc -noinit -allow-rewrite-rules -R "$C" "$ROOT" "$C/Rules.v"
accept honest "$C" Rules
forge copy-rhs "$C/Rules.vo" "$F/Rules.vo" level_one level_two
accept level-bound "$F" Rules
forge copy-rhs "$C/Rules.vo" "$F/Rules.vo" sort_one sort_two
accept sort-bound "$F" Rules
forge copy-rhs "$C/Rules.vo" "$F/Rules.vo" level_two level_one
refuse level "UndeclaredUniverse" "$F" Rules
forge copy-rhs "$C/Rules.vo" "$F/Rules.vo" sort_two sort_one
refuse sort "UndeclaredQualities" "$F" Rules
exit $fail
